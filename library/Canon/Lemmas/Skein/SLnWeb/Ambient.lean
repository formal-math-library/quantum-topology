/-
Webs moved by ambient diffeotopies which move the walls along themselves.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Ambient diffeotopies and webs

A diffeomorphism of the thickened surface respects the walls if at the wall it carries upward
vertical vectors to such vectors, and two points of a wall whose images lie on one wall at one
height lie on one wall at one height.  A smooth family of such diffeomorphisms starting at the
identity carries every web to an isotopic one.  This applies to the families `g × id` and
`id × f`, for `g` a diffeomorphism of the surface and `f` an increasing change of heights.

## Main definitions and results

* `Skein.RespectsWalls Φ`: the condition on a diffeomorphism.
* `Skein.FramedWeb.exists_isotopic_image`: the isotopy to the image.
* `Skein.FramedWeb.HasPicture.image`, `Skein.FramedWeb.AgreeOutside.image`,
  `Skein.NoEndBetween.image`: the data of a relation are carried along.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The map carries upward vertical vectors at the wall to upward vertical vectors, and separates
the heights on each wall: two points over the boundary whose images lie on one wall at the same
height lie on one wall at the same height. -/
def RespectsWalls (Φ : S × ℝ → S × ℝ) : Prop :=
  (∀ x : S × ℝ, x.1 ∈ I.boundary S → ∃ r : ℝ, 0 < r ∧
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ x ((0 : E), (1 : ℝ)) = ((0 : E), r)) ∧
    ∀ x y : S × ℝ, x.1 ∈ I.boundary S → y.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) (Φ x).1 = connectedComponentIn (I.boundary S) (Φ y).1 →
      (Φ x).2 = (Φ y).2 →
      connectedComponentIn (I.boundary S) x.1 = connectedComponentIn (I.boundary S) y.1 ∧
        x.2 = y.2

/-- A diffeomorphism of the thickened surface maps the points over the boundary onto them. -/
theorem fst_mem_boundary_diffeomorph_iff
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) (x : S × ℝ) :
    (Φ x).1 ∈ I.boundary S ↔ x.1 ∈ I.boundary S := by
  have h := KRel.mem_boundary_diffeomorph_iff Φ x
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h
  exact ⟨fun hx => (h.1 ⟨hx, trivial⟩).1, fun hx => (h.2 ⟨hx, trivial⟩).1⟩

/-- The same for the points over the interior. -/
theorem fst_mem_interior_diffeomorph_iff
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) (x : S × ℝ) :
    (Φ x).1 ∈ I.interior S ↔ x.1 ∈ I.interior S := by
  simp only [← I.compl_boundary, mem_compl_iff, fst_mem_boundary_diffeomorph_iff]

variable [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A diffeomorphism which respects the walls carries parametrised circles and edges of a web to
parametrised circles and edges of a web. -/
theorem IsWebParam.tangentMap_respectsWalls (h : IsWebParam n c e)
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΦ : RespectsWalls (I := I) Φ) :
    IsWebParam n (fun i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (c i t))
      (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t)) := by
  obtain ⟨hc, he, hcc, hce, hee, hbd, hht, hv⟩ := h
  have hΦd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ :=
    Φ.mdifferentiable (by simp)
  have hinj : ∀ x, Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ x) :=
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hcurve : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ),
      UniqueMDiffOn 𝓘(ℝ, ℝ) s → IsFramedCurve F s →
      IsFramedCurve (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (F t)) s := by
    intro F s hs hF
    refine ⟨Φ.contMDiff.comp_contMDiffOn hF.1,
      (Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1, fun t ht => ?_⟩
    rw [curveVelocity_tangentMap (hΦd _) ((hF.1 t ht).mdifferentiableWithinAt (by simp)) (hs t ht)]
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (hF.2.2 t ht) a b ?_
    refine hinj (F t).proj ?_
    rw [map_zero, map_add, map_smul, map_smul]
    exact hab
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  have hend : ∀ x, endTime x ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hvel : ∀ x, endVelocity (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t))
      x = mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (endFrame e x).proj (endVelocity e x) :=
    fun x => curveVelocity_tangentMap (hΦd _)
      (((he x.1).1.1 _ (hend x.2)).mdifferentiableWithinAt (by simp)) (hI _ (hend x.2))
  have hint := fst_mem_interior_diffeomorph_iff Φ
  have hbdy := fst_mem_boundary_diffeomorph_iff Φ
  refine ⟨fun i => ⟨hcurve _ _ uniqueMDiffOn_univ (hc i).1,
      fun t => by simp only [(hc i).2.1 t], fun t => (hint _).2 ((hc i).2.2 t)⟩,
    fun j => ⟨hcurve _ _ hI (he j).1, fun t ht => (hint _).2 ((he j).2 t ht)⟩,
    fun i i' t t' h => hcc i i' t t' (Φ.injective h),
    fun i j t t' ht' h => hce i j t t' ht' (Φ.injective h),
    fun j j' t ht t' ht' h => (hee j j' t ht t' ht' (Φ.injective h)).imp_right fun h' =>
      ⟨h'.1, h'.2.1, (hint _).2 h'.2.2⟩,
    fun x hx => ?_, fun x y hx hy h1 h2 => ?_, fun x hx => ?_⟩
  · have hx' : (endFrame e x).proj.1 ∈ I.boundary S := (hbdy _).1 hx
    obtain ⟨r, hr, heq⟩ := hbd x hx'
    obtain ⟨s, hs, hds⟩ := hΦ.1 _ hx'
    refine ⟨r * s, mul_pos hr hs, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (endFrame e x).proj (endFraming e x) = _
    rw [heq, show ((0 : E), r) = r • ((0 : E), (1 : ℝ)) by simp]
    exact ((map_smul _ r _).trans (congrArg (r • ·) hds)).trans (Prod.ext (smul_zero r) rfl)
  · have hx' : (endFrame e x).proj.1 ∈ I.boundary S := (hbdy _).1 hx
    have hy' : (endFrame e y).proj.1 ∈ I.boundary S := (hbdy _).1 hy
    obtain ⟨h3, h4⟩ := hΦ.2 _ _ hx' hy' h1 h2
    exact hht x y hx' hy' h3 h4
  · obtain ⟨hcard, hall⟩ := hv x ((hint _).1 hx)
    have hiff : ∀ y, (endFrame (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t))
        y).proj = (endFrame (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (e j t))
        x).proj ↔ (endFrame e y).proj = (endFrame e x).proj := fun y =>
      ⟨fun h => Φ.injective h, fun h => congrArg Φ h⟩
    refine ⟨by simp only [hiff, hcard], fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall y ((hiff y).1 hy)
    refine ⟨h1, congrArg (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ) h2,
      h3.imp_right fun h3 a r ha heq => h3 a r ha ?_⟩
    rw [hvel, hvel, (hiff y).1 hy] at heq
    refine hinj (endFrame e x).proj ?_
    rw [heq]
    exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

omit [IsManifold I ∞ S] in
/-- The oriented framed points of the image of a framed curve are the images of those of the
curve. -/
theorem framedPoints_tangentMap {Φ : S × ℝ → S × ℝ}
    (hΦ : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ)
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    (hs : UniqueMDiffOn 𝓘(ℝ, ℝ) s)
    (hF : ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t) :
    framedPoints (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (F t)) s =
      tangentPairMap Φ '' framedPoints F s := by
  have key : ∀ t ∈ s, ∀ a b c : ℝ, tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ
      ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + c • curveVelocity F s t⟩ = _ :=
    fun t ht a b c => tangentPairMap_framed (φ := Φ)
      (G := fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (F t)) rfl
      (curveVelocity_tangentMap (hΦ _) (hF t ht) (hs t ht)) a b c
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, key t ht a b c⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, key t ht a b c⟩

namespace FramedWeb

/-- **Isotopy by an ambient diffeotopy.**  A smooth family of diffeomorphisms which starts at the
identity and respects the walls carries a web to an isotopic web. -/
theorem exists_isotopic_image (W : FramedWeb I S n)
    {Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2)
    (h0 : ∀ x, Ψ 0 x = x) (hw : ∀ v, RespectsWalls (I := I) (Ψ v)) :
    ∃ W' : FramedWeb I S n, W.Isotopic W' ∧ W'.frames = tangentPairMap (Ψ 1) '' W.frames ∧
      W'.vertices = Ψ 1 '' W.vertices ∧ ∀ k, W'.states k = Ψ 1 '' W.states k := by
  obtain ⟨nC, nE, c, e, s, h, hfr, hvx, hst⟩ := W.exists_param
  let W' : FramedWeb I S n :=
    ⟨_, _, _, nC, nE, _, _, s, h.tangentMap_respectsWalls (Ψ 1) (hw 1), rfl, rfl, rfl⟩
  refine ⟨W', .rel _ _ ⟨nC, nE,
      fun u i t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u) (c i t),
      fun u j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u) (e j t), s,
      fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun u _ => h.tangentMap_respectsWalls (Ψ u) (hw u), ?_, ?_, ?_, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine hΨ.comp (f := fun p : ℝ × ℝ => (p.1, (c i p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((contMDiffOn_univ.1 (h.1 i).1.1).comp contMDiff_snd)
  · exact (continuous_tangentMap_family (Ψ := fun u x => Ψ u x) hΨ).comp
      (continuous_fst.prodMk ((continuousOn_univ.1 (h.1 i).1.2.1).comp continuous_snd))
  · refine hΨ.comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (e j p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((h.2.1 j).1.1.comp contMDiffOn_snd fun q hq => hq.2)
  · exact (continuous_tangentMap_family (Ψ := fun u x => Ψ u x) hΨ).comp_continuousOn
      (continuousOn_fst.prodMk ((h.2.1 j).1.2.1.comp continuousOn_snd fun q hq => hq.2))
  iterate 3
    have hid : (Ψ 0 : S × ℝ → S × ℝ) = id := funext h0
    simp only [hid, tangentMap_id, id_eq]
    first | exact hfr | exact hvx | exact hst
  · have hd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1) :=
      (Ψ 1).mdifferentiable (by simp)
    show webFrames _ _ = _
    rw [hfr, webFrames, webFrames, image_union, image_iUnion, image_iUnion]
    refine congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
    · exact framedPoints_tangentMap hd uniqueMDiffOn_univ fun t ht =>
        ((h.1 i).1.1 t ht).mdifferentiableWithinAt (by simp)
    · exact framedPoints_tangentMap hd
        (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)) fun t ht =>
        ((h.2.1 j).1.1 t ht).mdifferentiableWithinAt (by simp)
  · show webVertices _ = _
    rw [hvx]
    ext p
    constructor
    · rintro ⟨hp, x, rfl⟩
      exact ⟨_, ⟨(fst_mem_interior_diffeomorph_iff (Ψ 1) _).1 hp, x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨hp, x, rfl⟩, rfl⟩
      exact ⟨(fst_mem_interior_diffeomorph_iff (Ψ 1) _).2 hp, x, rfl⟩
  · intro k
    show webStates _ s k = _
    rw [hst]
    ext p
    constructor
    · rintro ⟨hp, x, rfl, hx⟩
      exact ⟨_, ⟨(fst_mem_boundary_diffeomorph_iff (Ψ 1) _).1 hp, x, rfl, hx⟩, rfl⟩
    · rintro ⟨_, ⟨hp, x, rfl, hx⟩, rfl⟩
      exact ⟨(fst_mem_boundary_diffeomorph_iff (Ψ 1) _).2 hp, x, rfl, hx⟩

end FramedWeb

/-! ### The product families -/

omit [IsManifold I ∞ S] in
/-- A diffeomorphism of the surface, times the identity, respects the walls. -/
theorem respectsWalls_prodMap_id (g : S ≃ₘ⟮I, I⟯ S) :
    RespectsWalls (I := I) (Prod.map g (id : ℝ → ℝ)) := by
  refine ⟨fun x _ => ⟨1, one_pos, ?_⟩, fun x y hx hy h1 h2 => ⟨?_, h2⟩⟩
  · rw [mfderiv_prodMap (g.mdifferentiable (by simp) x.1) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv I I g x.1)) rfl
  · have hsub : g.symm '' connectedComponentIn (I.boundary S) (g x.1) ⊆
        connectedComponentIn (I.boundary S) x.1 := by
      refine (isPreconnected_connectedComponentIn.image _
        g.symm.continuous.continuousOn).subset_connectedComponentIn ?_ ?_
      · exact ⟨g x.1, mem_connectedComponentIn ((KRel.mem_boundary_diffeomorph_iff g _).2 hx),
          g.symm_apply_apply x.1⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact (KRel.mem_boundary_diffeomorph_iff g.symm z).2
          (connectedComponentIn_subset _ _ hz)
    refine connectedComponentIn_eq (hsub ⟨g y.1, ?_, g.symm_apply_apply y.1⟩)
    rw [show connectedComponentIn (I.boundary S) (g x.1) =
      connectedComponentIn (I.boundary S) (g y.1) from h1]
    exact mem_connectedComponentIn ((KRel.mem_boundary_diffeomorph_iff g _).2 hy)

omit [IsManifold I ∞ S] in
/-- An increasing diffeomorphism of heights, times the identity, respects the walls. -/
theorem respectsWalls_id_prodMap {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hd : ∀ h, 0 < deriv f h) :
    RespectsWalls (I := I) (Prod.map (id : S → S) f) := by
  refine ⟨fun x _ => ⟨deriv f x.2, hd _, ?_⟩, fun x y _ _ h1 h2 =>
    ⟨h1, (strictMono_of_deriv_pos hd).injective h2⟩⟩
  rw [mfderiv_prodMap mdifferentiableAt_id (hf x.2).mdifferentiableAt, mfderiv_id,
    mfderiv_eq_fderiv]
  refine Prod.ext rfl ?_
  show fderiv ℝ f x.2 (1 : ℝ) = deriv f x.2
  exact fderiv_apply_one_eq_deriv

omit [IsManifold I ∞ S] in
/-- A diffeomorphism fixing the points over the boundary respects the walls. -/
theorem respectsWalls_of_fix {Φ : S × ℝ → S × ℝ}
    (hΦ : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ)
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x) : RespectsWalls (I := I) Φ :=
  ⟨fun _ hx => ⟨1, one_pos, mfderiv_vertical_of_fix hΦ hfix hx 1⟩, fun x y hx hy h1 h2 => by
    rw [hfix x hx, hfix y hy] at h1 h2
    exact ⟨h1, h2⟩⟩

/-! ### The data of the relations under a diffeomorphism -/

/-- A picture depends only on the values of the parametrisation on the region, when derivatives
within the region are unique. -/
theorem FramedWeb.HasPicture.congr {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {W : FramedWeb I S n} {φ φ' : P → S × ℝ}
    {B : Set P} {A : Set (TangentPair J P)} {X : Set P} {T : Fin n → Set P}
    (h : W.HasPicture φ B A X T) (hB : UniqueMDiffOn J B)
    (hφ : MDifferentiable J (I.prod 𝓘(ℝ, ℝ)) φ) (hφ' : MDifferentiable J (I.prod 𝓘(ℝ, ℝ)) φ')
    (heq : EqOn φ' φ B) : W.HasPicture φ' B A X T := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpair : EqOn (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ') (tangentPairMap φ)
      (pairsOver B : Set (TangentPair J P)) := by
    intro z hz
    obtain ⟨p, v, w⟩ := z
    have hd : @Eq (E' →L[ℝ] E × ℝ) (mfderiv J (I.prod 𝓘(ℝ, ℝ)) φ' p)
        (mfderiv J (I.prod 𝓘(ℝ, ℝ)) φ p) := by
      rw [← mfderivWithin_eq_mfderiv (hB p hz) (hφ' p), ← mfderivWithin_eq_mfderiv (hB p hz) (hφ p)]
      exact mfderivWithin_congr heq (heq hz)
    exact tangentPair_ext (heq hz) (congrArg (fun L : E' →L[ℝ] E × ℝ => L v) hd)
      (congrArg (fun L : E' →L[ℝ] E × ℝ => L w) hd)
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [heq.image_eq, h1]
    exact image_congr fun z hz => (hpair hz.2).symm
  · rw [heq.image_eq, (heq.mono inter_subset_right).image_eq, h2]
  · rw [heq.image_eq, (heq.mono inter_subset_right).image_eq, h3 k]

/-- The webs of a family are moved together by an ambient diffeotopy which respects the walls. -/
theorem FramedWeb.exists_isotopic_family {ι : Type*} (W : ι → FramedWeb I S n)
    {Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2)
    (h0 : ∀ x, Ψ 0 x = x) (hw : ∀ v, RespectsWalls (I := I) (Ψ v)) :
    ∃ W' : ι → FramedWeb I S n, ∀ i, (W i).Isotopic (W' i) ∧
      (W' i).frames = tangentPairMap (Ψ 1) '' (W i).frames ∧
      (W' i).vertices = Ψ 1 '' (W i).vertices ∧
      ∀ k, (W' i).states k = Ψ 1 '' (W i).states k := by
  choose W' hW' using fun i => (W i).exists_isotopic_image hΨ h0 hw
  exact ⟨W', hW'⟩

section Transport

variable {W W' V V' : FramedWeb I S n}
  (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))

omit [IsManifold I ∞ S] in
/-- The pairs of tangent vectors over the image of a set, among the images of such pairs. -/
theorem tangentPairMap_image_inter_pairsOver
    (X : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (B : Set (S × ℝ)) :
    tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ '' X ∩ pairsOver (Φ '' B) =
        tangentPairMap Φ '' (X ∩ pairsOver B) ∧
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ '' X \ pairsOver (Φ '' B) =
        tangentPairMap Φ '' (X \ pairsOver B) := by
  have key : ∀ z : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ z ∈ pairsOver (Φ '' B) ↔ z ∈ pairsOver B :=
    fun z => Φ.injective.mem_set_image
  constructor <;> ext x <;> constructor
  · rintro ⟨⟨z, hz, rfl⟩, hB⟩
    exact ⟨z, ⟨hz, (key z).1 hB⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (key z).2 hB⟩
  · rintro ⟨⟨z, hz, rfl⟩, hB⟩
    exact ⟨z, ⟨hz, fun h => hB ((key z).2 h)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h => hB ((key z).1 h)⟩

/-- A picture of a web is carried along by a diffeomorphism. -/
theorem FramedWeb.HasPicture.image {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {φ : P → S × ℝ} {B : Set P}
    {A : Set (TangentPair J P)} {X : Set P} {T : Fin n → Set P}
    (hφ : MDifferentiable J (I.prod 𝓘(ℝ, ℝ)) φ)
    (h : W.HasPicture φ B A X T) (hf : W'.frames = tangentPairMap Φ '' W.frames)
    (hv : W'.vertices = Φ '' W.vertices) (hs : ∀ k, W'.states k = Φ '' W.states k) :
    W'.HasPicture (Φ ∘ φ) B A X T := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hf, image_comp, (tangentPairMap_image_inter_pairsOver Φ _ _).1, h1, ← image_comp]
    refine image_congr fun z _ => ?_
    obtain ⟨p, v, w⟩ := z
    refine tangentPair_ext rfl ?_ ?_
    all_goals
      rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) (hφ p)]
      rfl
  · rw [hv, image_comp, image_comp, ← image_inter (f := ⇑Φ) Φ.injective, h2]
  · rw [hs, image_comp, image_comp, ← image_inter (f := ⇑Φ) Φ.injective, h3 k]

/-- Agreement outside a set is carried along by a diffeomorphism. -/
theorem FramedWeb.AgreeOutside.image {B : Set (S × ℝ)} (h : AgreeOutside B W V)
    (hWf : W'.frames = tangentPairMap Φ '' W.frames) (hWv : W'.vertices = Φ '' W.vertices)
    (hWs : ∀ k, W'.states k = Φ '' W.states k) (hVf : V'.frames = tangentPairMap Φ '' V.frames)
    (hVv : V'.vertices = Φ '' V.vertices) (hVs : ∀ k, V'.states k = Φ '' V.states k) :
    AgreeOutside (Φ '' B) W' V' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hWf, hVf, (tangentPairMap_image_inter_pairsOver Φ _ _).2,
      (tangentPairMap_image_inter_pairsOver Φ _ _).2, h1]
  · rw [hWv, hVv, ← image_sdiff (f := ⇑Φ) Φ.injective, ← image_sdiff (f := ⇑Φ) Φ.injective, h2]
  · rw [hWs, hVs, ← image_sdiff (f := ⇑Φ) Φ.injective, ← image_sdiff (f := ⇑Φ) Φ.injective, h3 k]

/-- The points of the image web are the images of those of the web. -/
theorem FramedWeb.carrier_image (hf : W'.frames = tangentPairMap Φ '' W.frames) :
    W'.carrier = Φ '' W.carrier := by
  rw [FramedWeb.carrier, FramedWeb.carrier, hf, ← image_comp, ← image_comp]
  rfl

omit [IsManifold I ∞ S] in
/-- Consecutiveness of ends is carried along by a diffeomorphism of the surface times an
increasing change of heights. -/
theorem NoEndBetween.image {B : Set (S × ℝ)} {x : S} {a b : ℝ}
    (h : NoEndBetween I B x {(x, a)} {(x, b)}) (hx : x ∈ I.boundary S) (g : S ≃ₘ⟮I, I⟯ S)
    {f : ℝ → ℝ} (hf : StrictMono f) :
    NoEndBetween I (Prod.map g f '' B) (g x) {(g x, f a)} {(g x, f b)} := by
  rintro _ ⟨p, hp, rfl⟩ hpb hcomp q rfl q' rfl hmem
  have hpb' : p.1 ∈ I.boundary S := (KRel.mem_boundary_diffeomorph_iff g _).1 hpb
  refine h p hp hpb' ((respectsWalls_prodMap_id g).2 (p.1, 0) (x, 0) hpb' hx hcomp rfl).1
    _ rfl _ rfl ?_
  exact ⟨hf.le_iff_le.1 hmem.1, hf.le_iff_le.1 hmem.2⟩

end Transport

end Skein
