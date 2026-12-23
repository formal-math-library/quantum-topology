import Canon.Bridge.Proofs.Skein.Equiv

/-!
# Thickening a framed link along its framing

`Canon.FramedLink` records a framed link of a manifold by closed curves with a vector field along
them that is nowhere tangent to them; the published notion `Skein.FramedLink` records it by the
union of embedded annuli.  The two are compared by thickening: the annuli have the curves as cores,
and across the cores they point in the direction of the vector field.

## Main definitions and results

* `Published3.Links.IsThickening`: a set is a thickening of a framed link.
* `Published3.Links.exists_isThickening`, `Published3.Links.exists_isThickening_coe`: every framed
  link of the one kind is compared with one of the other kind.
* `Published3.Links.IsThickening.linkClass_eq`: all thickenings of a link are isotopic.
* `Published3.Links.thickeningClass_map_toThickening`: links of `F × ℝ` in `F × (0, 1)`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The set `S` is a thickening of the framed link `L`, given by curves with vector fields: `S` is
swept out by a family of pairwise disjoint embedded bands, one for each component of `L`, and the
differential of the band at the point `(t, 0)` of its core takes a vector `(0, c)` across the band,
`c > 0`, to the framing vector of `L` at the parameter `t`.  In particular the core of the band is
the curve of the component. -/
def IsThickening (L : Canon.FramedLink I M) (S : Set M) : Prop :=
  ∃ b : Fin L.numComponents → ℝ × ℝ → M, Skein.IsBandFamily I b ∧ S = Skein.bandSet b ∧
    ∀ i t, ∃ c : ℝ, 0 < c ∧ tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), c)⟩ = L.band i t

/-- Every link of embedded annuli is a thickening of a link of curves with vector fields. -/
theorem exists_isThickening_coe (K : Skein.FramedLink I M) :
    ∃ L : Canon.FramedLink I M, IsThickening L K := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact ⟨bandLink hb.isBandGerm, b, hb, hK, fun i t => ⟨1, one_pos, rfl⟩⟩

variable [T2Space M] [FiniteDimensional ℝ E]

/-- Every link of curves with vector fields has a thickening, in a manifold without boundary. -/
theorem exists_isThickening [BoundarylessManifold I M] (L : Canon.FramedLink I M) :
    ∃ K : Skein.FramedLink I M, IsThickening L K := by
  obtain ⟨b, hb⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hthin := hfam ε hε le_rfl
  refine ⟨⟨Skein.bandSet (Skein.thinBand ε b), _, _, hthin, rfl⟩, _, hthin, rfl, fun i t =>
    ⟨ε⁻¹, inv_pos.2 hε, ?_⟩⟩
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ε * p.2)
  have hT : HasFDerivAt T ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul ε)
  have hTt : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T ⟨(t, 0), ((0 : ℝ), ε⁻¹)⟩ =
      ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ := by
    refine Bundle.TotalSpace.ext (Prod.ext rfl (mul_zero ε)) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T (t, 0) ((0 : ℝ), ε⁻¹) = ((0 : ℝ), (1 : ℝ))
    rw [hT.hasMFDerivAt.mfderiv]
    exact Prod.ext rfl (mul_inv_cancel₀ hε.ne')
  have hcomp : Skein.thinBand ε b i = b i ∘ T := funext fun p => Skein.thinBand_apply ε b i p.1 p.2
  have hd : Differentiable ℝ T := by fun_prop
  rw [← hb.2 i t, ← hTt, hcomp, tangentMap_comp (I' := 𝓘(ℝ, ℝ × ℝ))
    ((hb.1.1 i).mdifferentiable (by simp)) hd.mdifferentiable]
  rfl

/-- All thickenings of a link are isotopic: they have the class of the link. -/
theorem IsThickening.linkClass_eq {L : Canon.FramedLink I M} {K : Skein.FramedLink I M}
    (h : IsThickening L K) :
    linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid I M) K := by
  obtain ⟨b, hb, hK, hband⟩ := h
  have hg := hb.isBandGerm
  have hcore : ∀ i t, b i (t, 0) = L.curve i t := fun i t => by
    obtain ⟨c, -, h⟩ := hband i t
    exact congrArg Bundle.TotalSpace.proj h
  have hwidth : ∀ i t, ∃ c : ℝ, 0 < c ∧ framingVec L i t = c • coreWidth (I := I) b i t := by
    intro i t
    obtain ⟨c, hc, h⟩ := hband i t
    refine ⟨c, hc, ?_⟩
    have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) ((0 : ℝ), c) : E) = framingVec L i t :=
      congrArg (fun q : TangentBundle I M => (q.2 : E)) h
    let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0)
    have h2 : A ((0 : ℝ), c) = c • A ((0 : ℝ), (1 : ℝ)) := by
      rw [← map_smul]
      simp
    exact h1.symm.trans h2
  have hint : IsInterior L := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    show I.IsInteriorPoint (L.curve i t)
    rw [← hcore]
    exact hg.2.2.2.2 i t
  have himg : {x | ∃ i s, b i (s, 0) = x} = L.image := by
    ext x
    simp only [Canon.FramedLink.mem_image, mem_ofPred_eq, hcore]
    rfl
  rw [← germClass_eq_of_isBandFamily hb K hK]
  refine linkClass_eq_germClass_of_image hint hg himg fun i => ⟨1, .inl rfl, fun s j t e u hu => ?_⟩
  rw [hcore] at e
  obtain ⟨rfl, n, rfl⟩ := L.isFramedLinkBand.injective i j s t e
  have hper : framingVec L i (s + n) = framingVec L i s := by
    have := (L.isFramedLinkBand.periodic i).int_mul n s
    rw [mul_one] at this
    exact congrArg (fun q : TangentBundle I M => (q.2 : E)) this
  obtain ⟨c, hc, hw⟩ := hwidth i s
  have hpos : 0 < (1 - u) * c + u := by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [hu.2, mul_nonneg (sub_nonneg.2 hu.2) hc.le]
  have hind := linearIndependent_core hg i s
  rw [hper, hw, one_smul, smul_smul, ← add_smul]
  rw [LinearIndependent.pair_iff] at hind ⊢
  intro x y hxy
  obtain ⟨hx, hy⟩ := hind x (y * ((1 - u) * c + u)) (by rw [← hxy, smul_smul])
  exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hpos.ne'⟩

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [BoundarylessManifold I F]

/-- Carrying a link from `F × ℝ` to `F × (0, 1)` and back does not change its class. -/
theorem thickeningClass_map_toThickening (o : Manifold.Orientation I F)
    (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) :
    thickeningClass (L.map contMDiff_toThickening toThickening_injective
      (isOrientationPreserving_toThickening o).injective_mfderiv) = linkClass L := by
  refine linkClass_eq_of_isIsotopic (Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _)
    fun i => funext fun t => ?_)
  have hid : fromThickening ∘ toThickening = (id : F × ℝ → F × ℝ) :=
    funext fromThickening_toThickening
  have h := tangentMap_comp_at (I := I.prod 𝓘(ℝ)) (I' := I.prod 𝓘(ℝ)) (I'' := I.prod 𝓘(ℝ))
    (L.band i t) (f := toThickening) (g := fromThickening)
    (contMDiff_fromThickening.mdifferentiable (by simp) _)
    (contMDiff_toThickening.mdifferentiable (by simp) _)
  rw [hid, tangentMap_id] at h
  exact h

end Surface

end Published3.Links
