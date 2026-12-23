import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedLevel
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TopLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique

/-!
# Presented levels and regular levels

The regular levels of a function on a filling and the slices of a gradient-like field in the
interior with their presentations are two pictures of one thing. A regular level with connected
manifold is presented by a single slice, and a presentation of such a level gives a framed link
presenting the spin structure restricted to it, with the same residue.

## Main definitions

* `Canon.Bordism.interiorSpin`: a spin structure of a filling on its interior.

## Main results

* `Canon.SpatialFramedLink.PresentsSpin.of_pullback`;
* `Canon.IsPresentedLevel.exists_presentsSpin`, `Canon.Bordism.isPresentedLevel_of_presentsSpin`,
  `Canon.isPresentedLevel_of_empty`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

/-- A link presenting a spin structure pulled back along an orientation-preserving diffeomorphism
presents the spin structure itself. -/
theorem SpatialFramedLink.PresentsSpin.of_pullback {N N' : ClosedOrientedManifold 3}
    {F : SpatialFramedLink} {C : Finset (Fin F.numComponents)}
    {s : ManifoldSpinStructure N.orientation 3} {h : N'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier}
    (ho : IsOrientationPreserving N'.orientation N.orientation h)
    (hF : F.PresentsSpin C
      (s.pullback finrank_euclideanSpace_fin ho (h.contMDiff.of_le (by simp)))) :
    F.PresentsSpin C s := by
  obtain ⟨τ, ψ, σ, hτ, g, hs⟩ := hF
  refine ⟨τ, h ∘ ψ, fun i => h ∘ σ i, hτ, g.comp_diffeomorph h ho, fun K i hK γ hγ lk hlk => ?_⟩
  let p := PositiveFrames.push (n := 3) ho.symm_diffeomorph (h.symm.contMDiff.of_le (by simp))
  have hqp : (PositiveFrames.push (n := 3) ho (h.contMDiff.of_le (by simp))).comp (p.comp γ) =
      γ := by
    refine ContinuousMap.ext fun z => Subtype.ext (funext fun k => ?_)
    show tangentMap (𝓡 3) (𝓡 3) h (tangentMap (𝓡 3) (𝓡 3) h.symm ((γ z).1 k)) = _
    rw [← tangentMap_comp_at _ (h.mdifferentiable (by simp) _)
      (h.symm.mdifferentiable (by simp) _), show ⇑h ∘ ⇑h.symm = id from
      funext h.apply_symm_apply, tangentMap_id]
    rfl
  have hback : ∀ t w, tangentMap (𝓡 3) (𝓡 3) h.symm
      (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ((h ∘ ψ) ∘ toSphereThree)
        ⟨K.curve i t, w⟩) =
      tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) ⟨K.curve i t, w⟩ := by
    intro t w
    have hq : toSphereThree (K.curve i t) ∉ F.toLink.sphereImage := fun ⟨y, hy, e⟩ =>
      hK t (toSphereThree_injective e ▸ hy)
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree)
        (K.curve i t) := ((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp _
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    refine (tangentMap_comp_at (f := (h ∘ ψ) ∘ toSphereThree) (g := h.symm) ⟨K.curve i t, w⟩
      (h.symm.mdifferentiable (by simp) _) ((h.mdifferentiable (by simp) _).comp
        (g := h) (f := ψ ∘ toSphereThree) (K.curve i t) hd)).symm.trans ?_
    rw [← comp_assoc, ← comp_assoc, show ⇑h.symm ∘ ⇑h = id from funext h.symm_apply_apply,
      id_comp]
  have hfc : K.IsFrameCurve (ψ ∘ toSphereThree) i (p.comp γ) := fun t => by
    obtain ⟨h0, h1⟩ := hγ t
    refine ⟨?_, ?_⟩
    · show tangentMap (𝓡 3) (𝓡 3) h.symm _ = _
      rw [h0]
      exact hback t _
    · show tangentMap (𝓡 3) (𝓡 3) h.symm _ = _
      rw [h1]
      exact hback t _
  rw [← hqp, ← ManifoldSpinStructure.pullback_monodromy]
  exact hs K i hK _ hfc lk hlk

namespace Bordism

variable {M N : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}

/-- The spin structure of a filling on its interior. -/
def interiorSpin (W : Bordism M (ClosedOrientedManifold.empty 3))
    (τ : ManifoldSpinStructure W.orientation 4) :
    ManifoldSpinStructure W.interiorOrientation 4 :=
  τ.pullback finrank_euclideanSpace_fin W.isOrientationPreserving_interiorIncl
    (W.contMDiff_interiorIncl.of_le (by simp))

variable {f : W.carrier → ℝ} {c : ℝ} {v : W.Interior → EuclideanSpace ℝ (Fin 4)}
  {κ : N.carrier → W.Interior} {τ : ManifoldSpinStructure W.orientation 4}

/-- Reading the differential of a function in the interior. -/
theorem differential_comp_interiorIncl (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (x : W.Interior) (u : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) x u =
      differential (collarModel 3) 𝓘(ℝ, ℝ) f (W.interiorIncl x)
        (differential (𝓡 4) (collarModel 3) W.interiorIncl x u) := by
  rw [differential_comp (hf.mdifferentiableAt (by simp))
    (W.contMDiff_interiorIncl.mdifferentiableAt (by simp))]
  rfl

/-- The tangent map of a slice followed by the inclusion of the interior. -/
theorem tangentMap_interiorIncl_comp (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ)
    (e : TangentBundle (𝓡 3) N.carrier) :
    tangentMap (𝓡 4) (collarModel 3) W.interiorIncl (tangentMap (𝓡 3) (𝓡 4) κ e) =
      tangentMap (𝓡 3) (collarModel 3) (W.interiorIncl ∘ κ) e :=
  (tangentMap_comp_at e (W.contMDiff_interiorIncl.mdifferentiableAt (by simp))
    (hκ.mdifferentiableAt (by simp))).symm

/-- Along a slice on which the function increases with the field, the restricted spin structure
is the restriction. -/
theorem _root_.Canon.IsFlowSlice.restrictsTo_restrictSpin
    (h : IsFlowSlice W.interiorOrientation v N.orientation κ)
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) W.Interior))
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hd : ∀ y, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) (κ y) (v (κ y))) :
    W.RestrictsTo τ f (W.interiorIncl ∘ κ) (h.restrictSpin hv (W.interiorSpin τ)) := by
  refine (restrictsTo_iff_monodromy ((PositiveFrames.push W.isOrientationPreserving_interiorIncl
    (W.contMDiff_interiorIncl.of_le (by simp))).comp (h.frames hv)) (fun e i => ?_)
      fun e => ?_).2 ?_
  · show tangentMap (𝓡 4) (collarModel 3) W.interiorIncl (sliceTuple v κ e.1 i.castSucc) = _
    rw [sliceTuple_castSucc]
    exact tangentMap_interiorIncl_comp h.contMDiff _
  · show differential (collarModel 3) 𝓘(ℝ, ℝ) f
      (tangentMap (𝓡 4) (collarModel 3) W.interiorIncl (sliceTuple v κ e.1 (Fin.last 3))).proj
      (tangentMap (𝓡 4) (collarModel 3) W.interiorIncl (sliceTuple v κ e.1 (Fin.last 3))).2 < 0
    rw [sliceTuple_last]
    refine lt_of_eq_of_lt (differential_comp_interiorIncl hf (κ (e.1 0).proj) _).symm ?_
    rw [map_neg]
    exact neg_lt_zero.2 (hd _)
  · ext x
    exact congrArg τ.monodromy (singularHomologyMap_comp _ _ x)

/-- A slice identifying its manifold with a level on which the function increases with the field
is a regular level. -/
theorem _root_.Canon.IsFlowSlice.isRegularLevel
    (h : IsFlowSlice W.interiorOrientation v N.orientation κ)
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) (hinj : Injective κ)
    (hrange : range (W.interiorIncl ∘ κ) = f ⁻¹' {c})
    (hint : ∀ x, f x = c → (collarModel 3).IsInteriorPoint x)
    (hreg : ∀ x, f x = c → ¬ IsCriticalPoint (collarModel 3) f x)
    (hd : ∀ y, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) (κ y) (v (κ y))) :
    W.IsRegularLevel f c (W.interiorIncl ∘ κ) where
  isInteriorPoint := hint
  regular := hreg
  contMDiff := W.contMDiff_interiorIncl.comp h.contMDiff
  isEmbedding := ((W.contMDiff_interiorIncl.comp h.contMDiff).continuous.isClosedEmbedding
    (W.isOpenEmbedding_interiorIncl.injective.comp hinj)).isEmbedding
  range_eq := hrange
  differential_injective x := by
    rw [differential_comp (W.contMDiff_interiorIncl.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))]
    refine (bijective_differential (W.isLocalDiffeomorph_interiorIncl (κ x))
      (by simp)).1.comp ?_
    exact (injective_iff_map_eq_zero (differential (𝓡 3) (𝓡 4) κ x)).2 fun u hu =>
      h.eq_zero_of_differential_eq (r := 0) (hu.trans (zero_smul ℝ _).symm)
  oriented x e w hx he hw hneg := by
    obtain ⟨y, h4, hy, hp⟩ :=
      W.isOrientationPreserving_interiorIncl.isPositiveTangentFrame (h.oriented e he)
    have hyx : W.interiorIncl (κ x) = y := by
      rw [← hy (Fin.last 3)]
      show _ = W.interiorIncl (sliceTuple v κ e (Fin.last 3)).proj
      rw [sliceTuple_last, hx]
    subst hyx
    let φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      differential (collarModel 3) 𝓘(ℝ, ℝ) f (W.interiorIncl (κ x))
    obtain ⟨q, u⟩ := w
    obtain rfl : q = W.interiorIncl (κ x) := hw
    have hw0 : φ u < 0 := hneg
    refine ⟨W.interiorIncl (κ x), h4, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact congrArg (W.interiorIncl ∘ κ) (hx j)
    let G : TangentBundle (𝓡 4) W.Interior →
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
      fun z => (tangentMap (𝓡 4) (collarModel 3) W.interiorIncl z).2
    let V : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))) →
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
      fun i => G (sliceTuple v κ e (Fin.cast h4 i))
    have hV : IsPositiveFrame (W.orientation.orient (W.interiorIncl (κ x))) V := hp
    have hVj : ∀ j : Fin 3, V (Fin.cast h4.symm j.castSucc) =
        (tangentMap (𝓡 3) (collarModel 3) (W.interiorIncl ∘ κ) (e j)).2 := fun j => by
      show G (sliceTuple v κ e j.castSucc) = _
      rw [sliceTuple_castSucc]
      exact congrArg (fun z : TangentBundle (collarModel 3) W.carrier =>
        (z.2 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)))
        (tangentMap_interiorIncl_comp h.contMDiff (e j))
    have hzero : ∀ i, i ≠ Fin.cast h4.symm (Fin.last 3) → φ (V i) = 0 := fun i hi => by
      obtain ⟨i, rfl⟩ : ∃ k, Fin.cast h4.symm k = i := ⟨Fin.cast h4 i, Fin.ext rfl⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun e' => hi (congrArg _ e')
      have hc : f ∘ W.interiorIncl ∘ κ = fun _ => c :=
        funext fun z => hrange.le (mem_range_self z)
      have hz : differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl ∘ κ) x (e j).2 = 0 := by
        rw [hc, differential, mfderiv_const]
        rfl
      rw [differential_comp (hf.mdifferentiableAt (by simp))
        ((W.contMDiff_interiorIncl.comp h.contMDiff).mdifferentiableAt (by simp))] at hz
      rw [hVj]
      show φ (mfderiv (𝓡 3) (collarModel 3) (W.interiorIncl ∘ κ) (e j).proj (e j).2) = 0
      rw [hx j]
      exact hz
    have hlast : φ (V (Fin.cast h4.symm (Fin.last 3))) < 0 := by
      show φ (G (sliceTuple v κ e (Fin.last 3))) < 0
      rw [sliceTuple_last, hx 0]
      refine lt_of_eq_of_lt (differential_comp_interiorIncl hf (κ x) _).symm ?_
      rw [map_neg]
      exact neg_lt_zero.2 (hd x)
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2
      (hV.update_of_apply_neg (Fintype.card_fin _) (φ := φ.toLinearMap) hzero hlast hw0)
    obtain ⟨i, rfl⟩ : ∃ k, Fin.cast h4.symm k = i := ⟨Fin.cast h4 i, Fin.ext rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine Eq.trans ?_ (update_self (β := fun _ => EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 1)) (Fin.cast h4.symm (Fin.last 3)) u V).symm
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      erw [Fin.snoc_last]
    · refine Eq.trans ?_
        ((update_of_ne ((Fin.cast_injective _).ne (Fin.castSucc_lt_last j).ne) _ _).trans
          (hVj j)).symm
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      erw [Fin.snoc_castSucc]

/-- On a regular level the function increases with a gradient-like field of the interior. -/
theorem differential_pos_of_regular (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hgrad : IsGradientLike (f ∘ W.interiorIncl) v) {x : W.Interior}
    (hreg : ¬ IsCriticalPoint (collarModel 3) f (W.interiorIncl x)) :
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) x (v x) :=
  hgrad.2.1 x fun hx => hreg ((W.isCriticalPoint_interiorIncl_iff hf x).1 hx)

variable {ι : N.carrier → W.carrier} {s : ManifoldSpinStructure N.orientation 3}
  {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) W.Interior)}

/-- A presented connected regular level has a link presenting its restricted spin structure with
the residue of the presentation. -/
theorem _root_.Canon.IsPresentedLevel.exists_presentsSpin [ConnectedSpace N.carrier]
    {m : ZMod 16} {fl : Prop} (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hgrad : IsGradientLike (f ∘ W.interiorIncl) v)
    (hP : IsPresentedLevel hv (W.interiorSpin τ) (f ∘ W.interiorIncl) c m fl)
    (hι : W.IsRegularLevel f c ι) (hs : W.RestrictsTo τ f ι s) :
    ∃ (F : SpatialFramedLink) (C : Finset (Fin F.numComponents)),
      F.PresentsSpin C s ∧ F.HasRokhlinResidue C m := by
  obtain ⟨n, P, hinj, hunion, hm⟩ := hP
  have hmem : ∀ i y, f (W.interiorIncl ((P i).map y)) = c := fun i y =>
    hunion.subset (mem_iUnion_of_mem i (mem_range_self y))
  set A : Fin n → Set N.carrier := fun i => ι ⁻¹' range (W.interiorIncl ∘ (P i).map)
  have hclosed : ∀ i, IsClosed (A i) := fun i => (isCompact_range
    (W.contMDiff_interiorIncl.continuous.comp
      (P i).isFlowSlice.contMDiff.continuous)).isClosed.preimage hι.contMDiff.continuous
  have hdisj : ∀ i j x, x ∈ A i → x ∈ A j → i = j := fun i j x ⟨y, hy⟩ ⟨z, hz⟩ =>
    congrArg Sigma.fst (@hinj ⟨i, y⟩ ⟨j, z⟩ (W.isOpenEmbedding_interiorIncl.injective
      (hy.trans hz.symm)))
  have hcover : ∀ x, ∃ i, x ∈ A i := fun x => by
    have hx : f (ι x) = c := hι.range_eq.le (mem_range_self x)
    obtain ⟨z, hz⟩ : ι x ∈ range W.interiorIncl :=
      W.range_interiorIncl.superset (hι.isInteriorPoint _ hx)
    obtain ⟨i, y, hy⟩ := mem_iUnion.1 (hunion.superset (show z ∈ (f ∘ W.interiorIncl) ⁻¹' {c} by
      show f (W.interiorIncl z) = c; rw [hz, hx]))
    exact ⟨i, y, (congrArg W.interiorIncl hy).trans hz⟩
  have huniv : ∀ i, A i = univ := fun i => by
    refine IsClopen.eq_univ ⟨hclosed i, ?_⟩ ?_
    · have : A i = (⋃ j : {j // j ≠ i}, A j)ᶜ := by
        ext x
        refine ⟨fun hx hx' => ?_, fun hx => ?_⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
          exact j.2 (hdisj _ _ x hj hx)
        · obtain ⟨j, hj⟩ := hcover x
          by_contra hi
          exact hx (mem_iUnion.2 ⟨⟨j, fun e => hi (e ▸ hj)⟩, hj⟩)
      rw [this]
      exact (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j).isOpen_compl
    · have := (P i).connected
      obtain ⟨y⟩ := (inferInstance : Nonempty (P i).space.carrier)
      obtain ⟨x, hx⟩ := hι.range_eq.superset (hmem i y)
      exact ⟨x, y, hx.symm⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨i, -⟩ := hcover x₀
  have hone : ∀ j, j = i := fun j => hdisj j i x₀ (huniv j ▸ mem_univ _) (huniv i ▸ mem_univ _)
  have hres : (P i).residue = m := by
    rw [← hm, Finset.sum_eq_single i (fun j _ hj => absurd (hone j) hj) fun h =>
      absurd (Finset.mem_univ i) h]
  have hrange : range (W.interiorIncl ∘ (P i).map) = f ⁻¹' {c} := by
    refine Subset.antisymm (range_subset_iff.2 (hmem i)) fun z hz => ?_
    obtain ⟨x, rfl⟩ := hι.range_eq.superset hz
    exact (huniv i).superset (mem_univ x)
  have hd : ∀ y, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) ((P i).map y)
      (v ((P i).map y)) := fun y => differential_pos_of_regular hf hgrad
    (hι.regular _ (hmem i y))
  have hl := (P i).isFlowSlice.isRegularLevel hf
    (fun y z e => eq_of_heq (Sigma.mk.inj (@hinj ⟨i, y⟩ ⟨i, z⟩ e)).2) hrange hι.isInteriorPoint
    hι.regular hd
  obtain ⟨h, ho, he⟩ := hι.exists_diffeomorph hf hl
  refine ⟨(P i).link, (P i).sublink, SpatialFramedLink.PresentsSpin.of_pullback ho ?_,
    hres ▸ (P i).hasResidue⟩
  suffices hr : W.RestrictsTo τ f (W.interiorIncl ∘ (P i).map)
      (s.pullback finrank_euclideanSpace_fin ho (h.contMDiff.of_le (by simp))) from
    (hl.existsUnique_restrictsTo hf τ).unique
      ((P i).isFlowSlice.restrictsTo_restrictSpin hv hf hd) hr ▸ (P i).presents
  intro γ δ hδ hδd
  rw [ManifoldSpinStructure.pullback_monodromy]
  refine hs _ δ (fun z k => (hδ z k).trans ?_) hδd
  rw [← he]
  exact tangentMap_comp_at _ (hι.contMDiff.mdifferentiableAt (by simp))
    (h.mdifferentiable (by simp) _)

/-- A connected regular level whose restricted spin structure is presented by a sublink of known
residue is a presented level. -/
theorem isPresentedLevel_of_presentsSpin [ConnectedSpace N.carrier]
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) W.Interior))
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hgrad : IsGradientLike (f ∘ W.interiorIncl) v) (hι : W.IsRegularLevel f c ι)
    (hs : W.RestrictsTo τ f ι s) {F : SpatialFramedLink} {C : Finset (Fin F.numComponents)}
    {m : ZMod 16} (hF : F.PresentsSpin C s) (hm : F.HasRokhlinResidue C m) :
    IsPresentedLevel hv (W.interiorSpin τ) (f ∘ W.interiorIncl) c m False := by
  have hmem : ∀ x, f (ι x) = c := fun x => hι.range_eq.le (mem_range_self x)
  let κ : N.carrier → W.Interior := fun x => ⟨ι x, hι.isInteriorPoint _ (hmem x)⟩
  have hκc : Continuous κ := hι.contMDiff.continuous.subtype_mk _
  have hκs : ContMDiff (𝓡 3) (𝓡 4) ∞ κ := fun x =>
    IsLocalDiffeomorphAt.contMDiffAt_of_comp_o (g := κ) (W.isLocalDiffeomorph_interiorIncl (κ x))
      hκc.continuousAt (hι.contMDiff x :
        ContMDiffAt (𝓡 3) (collarModel 3) ∞ (W.interiorIncl ∘ κ) x)
  have hd : ∀ y, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) (κ y) (v (κ y)) := fun y =>
    differential_pos_of_regular hf hgrad (hι.regular _ (hmem y))
  have hκ : IsFlowSlice W.interiorOrientation v N.orientation κ := by
    refine ⟨hκs, fun e he => ?_⟩
    obtain ⟨x, -, hx, -⟩ := id he
    refine W.isOrientationPreserving_interiorIncl.isPositiveTangentFrame_of_image
      finrank_euclideanSpace_fin (x := κ x) (fun i => ?_) ?_
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [sliceTuple_last, hx]
      · rw [sliceTuple_castSucc]; exact congrArg κ (hx j)
    let w : TangentBundle (collarModel 3) W.carrier :=
      tangentMap (𝓡 4) (collarModel 3) W.interiorIncl ⟨κ x, -v (κ x)⟩
    have hneg : differential (collarModel 3) 𝓘(ℝ, ℝ) f w.proj w.2 < 0 := by
      refine lt_of_eq_of_lt (differential_comp_interiorIncl hf (κ x) _).symm ?_
      rw [map_neg]
      exact neg_lt_zero.2 (hd x)
    convert hι.oriented x e w hx he rfl hneg using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, sliceTuple_last, hx]
    · rw [Fin.snoc_castSucc, sliceTuple_castSucc, tangentMap_interiorIncl_comp hκs]
      rfl
  refine ⟨1, fun _ => ⟨N, κ, hκ, inferInstance, F, C, m, ?_, hm, False.elim⟩, ?_, ?_, by simp⟩
  · rwa [(hι.existsUnique_restrictsTo hf τ).unique (hκ.restrictsTo_restrictSpin hv hf hd) hs]
  · rintro ⟨i, y⟩ ⟨j, z⟩ e
    obtain rfl : i = j := Subsingleton.elim i j
    exact congrArg (Sigma.mk i) (hι.isEmbedding.injective (congrArg W.interiorIncl e))
  · ext z
    simp only [mem_iUnion, mem_range, mem_preimage, mem_singleton_iff, comp_apply]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨i, y, rfl⟩
      exact hmem y
    · obtain ⟨x, hx⟩ := hι.range_eq.superset hz
      exact ⟨0, x, W.isOpenEmbedding_interiorIncl.injective hx⟩

end Bordism

/-- An empty level is presented with residue zero. -/
theorem isPresentedLevel_of_empty {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    {oX : ManifoldOrientation (𝓡 4) X} {v : X → EuclideanSpace ℝ (Fin 4)}
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    (τ : ManifoldSpinStructure oX 4) {f : X → ℝ} {c : ℝ} (hc : f ⁻¹' {c} = ∅) (fl : Prop) :
    IsPresentedLevel hv τ f c 0 fl :=
  ⟨0, fun i => i.elim0, fun p => p.1.elim0, by simp [hc], by simp⟩

end Canon

end
