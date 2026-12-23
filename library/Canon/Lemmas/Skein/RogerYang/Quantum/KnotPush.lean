/-
Framed links of the thickened punctured surface as generalized framed links.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.OpensRestrict

/-!
# From the skein algebra of the punctured surface to the algebra of arcs and links

A framed link of `U × ℝ`, for an open subset `U` of `Sbar` that contains no puncture, is a
generalized framed link without arcs.  This induces a linear map from the Kauffman bracket skein
algebra of `U` at `A = q = s ^ 2` to the skein module of arcs and links.

## Main results

* `Skein.RogerYang.exists_linearMap_skeinModule`: the linear map.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {U : TopologicalSpace.Opens Sbar}

/-- The inclusion of the thickened open subset. -/
def pushPt (p : U × ℝ) : Sbar × ℝ :=
  (p.1.1, p.2)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem injective_pushPt : Function.Injective (pushPt (U := U)) :=
  fun _ _ h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem contMDiff_pushPt :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (pushPt (U := U)) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd

omit [T2Space Sbar] in
/-- The inclusion of the thickened open subset preserves the orientation. -/
theorem preserves_pushPt (o : Manifold.Orientation (𝓡 2) Sbar) :
    (thickenedOrientation (o.restrictOpens U)).Preserves (thickenedOrientation o)
      (pushPt (U := U)) :=
  preserves_prodMap_id_of_contMDiff contMDiff_subtype_val (o.restrictOpens_preserves U)

omit [T2Space Sbar] in
/-- Bands in `U × ℝ` are bands of a generalized framed link when `U` contains no puncture. -/
theorem isLinkParam_pushPt (hU : ∀ x : U, x.1 ∉ V) {n : ℕ} {b : Fin n → ℝ × ℝ → U × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b) (a : Fin 0 → ℝ × ℝ → Sbar × ℝ) :
    IsLinkParam V (fun i => pushPt ∘ b i) a := by
  have hd : ∀ y ∈ bandSet b, Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (pushPt (U := U)) y) := fun y _ => by
    have e : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (pushPt (U := U)) y =
        (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → Sbar) y.1).prodMap
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) y.2) :=
      mfderiv_prodMap ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        mdifferentiableAt_id
    rw [e, Manifold.mfderiv_opens_subtype_val, mfderiv_id]
    exact Function.injective_id.prodMap Function.injective_id
  refine ⟨hb.comp_of_injOn contMDiff_pushPt injective_pushPt.injOn hd
      fun y _ => BoundarylessManifold.isInteriorPoint, ?_, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
  · rintro p ⟨i, σ, t, -, rfl⟩
    exact hU _
  · rw [arcBandSet, disjoint_iUnion_right]
    exact fun j => j.elim0

/-- The generalized framed link of a framed link of the thickened open subset. -/
def pushLink (hU : ∀ x : U, x.1 ∉ V) (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)) : Link V :=
  ⟨pushPt '' (K : Set (U × ℝ)), by
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    have hK' : (K : Set (U × ℝ)) = bandSet b := hK
    refine ⟨n, 0, _, Fin.elim0, isLinkParam_pushPt hU hb _, ?_⟩
    rw [hK', bandSystemSet_fin_zero_right]
    exact (bandSet_comp _ _).symm⟩

/-- Isotopic framed links give isotopic generalized framed links. -/
theorem mk_pushLink_eq_of_isotopicB (hU : ∀ x : U, x.1 ∉ V)
    {K K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)} (h : K.IsotopicB K') :
    LinkClass.mk (pushLink hU K) = LinkClass.mk (pushLink hU K') := by
  induction h with
  | refl K => rfl
  | symm K K' _ ih => exact ih.symm
  | trans K K' K'' _ _ ih ih' => exact ih.trans ih'
  | rel K K' h =>
    obtain ⟨n, F, hF, hfam, h0, h1⟩ := h
    refine Quot.sound ⟨n, 0, fun r i => pushPt ∘ F r i, fun _ => Fin.elim0,
      ⟨fun i => contMDiff_pushPt.comp (hF i), fun j => j.elim0⟩,
      fun r hr => isLinkParam_pushPt hU (hfam r hr) _, ?_, ?_⟩
    · rw [bandSystemSet_fin_zero_right]
      exact (congrArg (pushPt '' ·) h0).trans (bandSet_comp _ _).symm
    · rw [bandSystemSet_fin_zero_right]
      exact (congrArg (pushPt '' ·) h1).trans (bandSet_comp _ _).symm

variable (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- A crossing of vertical ribbons in `U × ℝ` is a crossing of generalized framed links. -/
theorem isCrossingTriple_pushLink (hU : ∀ x : U, x.1 ∉ V)
    {Kp KA KB : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)} {X : Set U} {L : Type*}
    (h : StatedTangle.IsSkeinTriple (o.restrictOpens U) (RibbonCurl.ofLink X L Kp)
      (RibbonCurl.ofLink X L KA) (RibbonCurl.ofLink X L KB)) :
    IsCrossingTriple o (pushLink hU Kp) (pushLink hU KA) (pushLink hU KB) := by
  obtain ⟨φ, ⟨hφs, hφo, hφi⟩, ⟨n, m, c, a, hP, hK, hov, hun⟩, e1, e2, e3, e4, e5, -, -⟩ := h
  obtain rfl := hP.eq_zero_of_boundaryless
  have hinj := injective_pushPt (U := U)
  refine ⟨pushPt ∘ φ, ⟨contMDiff_pushPt.comp hφs, fun p =>
      (preserves_pushPt o (φ p)).comp (hφo p) ((contMDiff_pushPt).mdifferentiableAt (by simp))
        (hφs.mdifferentiableAt (by simp)), fun p hp q hq e => hφi hp hq (hinj e)⟩,
    fun p _ => hU _, ⟨n, 0, fun i => pushPt ∘ c i, Fin.elim0, isLinkParam_pushPt hU hP.1.1 _,
      ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hK' : (Kp : Set (U × ℝ)) = bandSystemSet c a := hK
    rw [bandSystemSet_fin_zero_right]
    refine Eq.trans ?_ (bandSet_comp _ _).symm
    change pushPt '' (Kp : Set (U × ℝ)) = _
    rw [hK', bandSystemSet_fin_zero_right]
  · rcases hov with ⟨i, t₀, k, e, hk, he, hb⟩ | ⟨i, -⟩
    · exact Or.inl ⟨i, t₀, k, e, hk, he, fun x hx y hy => congrArg pushPt (hb x hx y hy)⟩
    · exact i.elim0
  · rcases hun with ⟨i, t₀, k, e, hk, he, hb⟩ | ⟨i, -⟩
    · exact Or.inl ⟨i, t₀, k, e, hk, he, fun x hx y hy => congrArg pushPt (hb x hx y hy)⟩
    · exact i.elim0
  all_goals rw [image_comp]
  · exact (image_inter hinj).symm.trans (by rw [image_comp]; exact congrArg (pushPt '' ·) e1)
  · exact (image_inter hinj).symm.trans (by rw [image_comp]; exact congrArg (pushPt '' ·) e2)
  · exact (image_inter hinj).symm.trans (by rw [image_comp]; exact congrArg (pushPt '' ·) e3)
  · exact (image_sdiff hinj _ _).symm.trans
      ((congrArg (pushPt '' ·) e4).trans (image_sdiff hinj _ _))
  · exact (image_sdiff hinj _ _).symm.trans
      ((congrArg (pushPt '' ·) e5).trans (image_sdiff hinj _ _))

omit [T2Space Sbar] in
/-- The skein module of arcs and links kills its relators. -/
theorem mk_relator_eq_zero [T2Space Sbar] {x : LinkClass V →₀ R} (hx : x ∈ relators o R s u) :
    (Submodule.Quotient.mk x : SkeinModule o R s u) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)

/-- **The skein algebra of the punctured surface maps to the algebra of arcs and links.** -/
theorem exists_linearMap_skeinModule (hU : ∀ x : U, x.1 ∉ V) :
    ∃ f : Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2) →ₗ[R]
        SkeinModule o R s u,
      ∀ K, f (Skein.SkeinModule.mk _ R (s ^ 2) K) = SkeinModule.mk o R s u (pushLink hU K) := by
  let g : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ) → SkeinModule o R s u := fun K =>
    SkeinModule.mk o R s u (pushLink hU K)
  have hiso : ∀ K K', K.IsotopicB K' → g K = g K' := fun K K' h =>
    congrArg (fun c => (Submodule.Quotient.mk (Finsupp.single c 1) : SkeinModule o R s u))
      (mk_pushLink_eq_of_isotopicB hU h)
  have hinv : (((s ^ 2)⁻¹ : Rˣ) : R) = ((s⁻¹ ^ 2 : Rˣ) : R) := by rw [inv_pow]
  refine ⟨Skein.SkeinModule.lift _ R (s ^ 2) g hiso (fun Lp L0 Li h => ?_) (fun L L' h => ?_),
    fun K => Skein.SkeinModule.lift_mk _ R (s ^ 2) g hiso _ _ K⟩
  · obtain ⟨Kp, KA, KB, ht, hp, hA, hB⟩ :=
      h.exists_isSkeinTriple_ofLink (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) ∅ Unit
    rw [hiso _ _ (RibbonCurl.bandIsotopic_of_ofLink hp).isotopic,
      hiso _ _ (RibbonCurl.bandIsotopic_of_ofLink hA).isotopic,
      hiso _ _ (RibbonCurl.bandIsotopic_of_ofLink hB).isotopic, hinv]
    have h0 := mk_relator_eq_zero o R s u (Or.inl (Or.inl (Or.inl
      ⟨_, _, _, isCrossingTriple_pushLink o hU ht, rfl⟩)))
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
    exact h0
  · obtain ⟨φ, ⟨hφs, hφo, hφi⟩, hd, hu⟩ := h
    have hinj := injective_pushPt (U := U)
    have ht : IsTrivialLoopUnion o (pushLink hU L) (pushLink hU L') :=
      ⟨pushPt ∘ φ, ⟨contMDiff_pushPt.comp hφs, fun p =>
          (preserves_pushPt o (φ p)).comp (hφo p) (contMDiff_pushPt.mdifferentiableAt (by simp))
            (hφs.mdifferentiableAt (by simp)), fun p hp q hq e => hφi hp hq (hinj e)⟩,
        fun p _ => hU _, by rw [image_comp]; exact (disjoint_image_iff hinj).2 hd,
        (congrArg (pushPt '' ·) hu).trans (by rw [image_union, image_comp]; rfl)⟩
    have h0 := mk_relator_eq_zero o R s u (Or.inl (Or.inr ⟨_, _, ht, rfl⟩))
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h0
    refine (eq_neg_of_add_eq_zero_left h0).trans ?_
    rw [hinv, ← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add]
    rfl

end Skein.RogerYang
