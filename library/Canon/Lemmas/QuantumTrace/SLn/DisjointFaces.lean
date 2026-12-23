/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.QuantumTrace.FaceCutBase
import Canon.Lemmas.QuantumTrace.SLn.FaceProduct
import Canon.Lemmas.Skein.SLnCut.Summand

/-!
# The trace of a disjoint union of triangles

When no two sides are glued, every face is a summand of the surface and a web has one lift to the
faces, the family of its parts.  A value of the webs of one triangle gives on such a surface the
product over the faces of the values of the parts: this is multiplicative, kills the relators,
since a relator changes the part in one face only, and is homogeneous if the value on the
triangle is.

## Main statements

* `SLnTriangle.exists_isCutTrace_of_injective`: the trace of a disjoint union of triangles.
* `SLnTriangle.isSLnTriangleMap_of_isCutTrace`: it is the triangle map on each triangle.
-/

open scoped Manifold ContDiff
open Set Function Surface

universe u v w

noncomputable section

namespace SLnTriangle

variable {n : ℕ} {F : Type v} [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}
  {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {φ₀ : Skein.StatedSLnSkein n o' R (w ^ n) →ₐ[R] Skein.FockGoncharovTorus R w τ n}
  {E : Type w} {lam : IdealTriangulation S F E} {χ : F → D → S}

/-- A value of the webs of a triangle is homogeneous when it has on each side only the exponents
prescribed by the ends. -/
def IsTriangleHomogeneous (φ₀ : Skein.StatedSLnSkein n o' R (w ^ n) →ₐ[R]
    Skein.FockGoncharovTorus R w τ n) : Prop :=
  ∀ (U : Skein.FramedWeb (𝓡∂ 2) D n) (nC nE : ℕ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ))
    (s : Fin nE → Bool → Fin n), Skein.IsWebParam n c e → U.frames = Skein.webFrames c e →
    U.vertices = Skein.webVertices e → U.states = Skein.webStates e s →
    φ₀ (Skein.StatedSLnSkein.mk o' R (w ^ n) U) ∈ Submodule.span R
      (Skein.QuantumTorus.e w (τ.nForm n) '' {a | ∀ (k : Fin 3) (b : SmallVertex n),
        (b.1 (k + 2) : ℕ) = 0 → a (τ.smallVertex () b) = endSum τ e s () k b})

variable {c : S → D}

section Parts

variable (h : ∀ f, Skein.IsSummand o' o (χ f) c)
  (hdisj : ∀ f g, f ≠ g → Disjoint (range (χ f)) (range (χ g)))
include hdisj

omit [Fintype F] in
/-- **The one lift to the faces.**  A web of a disjoint union of summands has only the family of
its parts as lift. -/
theorem faceLifts_eq_singleton (W : Skein.FramedWeb (𝓡∂ 2) S n) :
    W.faceLifts χ = {fun f => (h f).webPart W} := by
  ext L
  constructor
  · intro hL
    refine funext fun f => Skein.FramedWeb.ext ?_ ?_ (funext fun k => ?_)
    · rw [(hL.1 f).1, (h f).webPart_frames]
    · rw [(hL.1 f).2.1, (h f).webPart_vertices]
    · rw [(h f).webPart_states]
      ext p
      constructor
      · intro hp
        exact ((hL.1 f).2.2 k p ((h f).boundary _ ((L f).states_subset hp).2)).1 hp
      · intro hp
        exact ((hL.1 f).2.2 k p (W.states_subset hp).2).2 hp
  · rintro rfl
    refine ⟨fun f => ⟨(h f).webPart_frames W, (h f).webPart_vertices W,
      fun k p _ => by rw [(h f).webPart_states]; rfl⟩, fun k f g x y t he => ?_⟩
    obtain rfl : f = g := by_contra fun hne =>
      disjoint_left.1 (hdisj f g hne) (mem_range_self x) (he ▸ mem_range_self y)
    rw [(h f).injective he]

/-- **The value on a disjoint union of summands.**  The product over the summands of the values
of the parts factors through the stated skein algebra. -/
theorem exists_algHom_faceProd_webPart (hcover : ∀ x, ∃ f, x ∈ range (χ f))
    (φ₀ : Skein.StatedSLnSkein n o' R (w ^ n) →ₐ[R] Skein.FockGoncharovTorus R w τ n) :
    ∃ Φ : Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R] Skein.QuantumTorus R w (faceForm n F),
      ∀ W, Φ (Skein.StatedSLnSkein.mk o R (w ^ n) W) =
        faceProd φ₀ (fun f => (h f).webPart W) := by
  classical
  let G : FreeAlgebra R (Skein.FramedWeb (𝓡∂ 2) S n) →ₐ[R]
      Skein.QuantumTorus R w (faceForm n F) :=
    FreeAlgebra.lift R fun W => faceProd φ₀ fun f => (h f).webPart W
  have hG : ∀ W, G (FreeAlgebra.ι R W) = faceProd φ₀ (fun f => (h f).webPart W) :=
    fun W => FreeAlgebra.lift_ι_apply _ _
  have rel : ∀ ⦃x y⦄, Skein.statedSLnSkeinRel n o R (w ^ n) x y → G x = G y := by
    rintro _ _ (⟨W, W', hi, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨W₁, W₂, W, hW, rfl, rfl⟩)
    · rw [hG, hG]
      exact Finset.noncommProd_congr rfl (fun f _ => by
        rw [faceFactor, faceFactor,
          Skein.StatedSLnSkein.mk_eq_of_isotopic ((h f).webPart_isotopic hi)]) _
    · obtain ⟨f₀, hm, hsame⟩ :=
        Skein.IsSummand.mapDomain_mem_relators h hcover hdisj (w ^ n) hr
      rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum]
      simp only [map_smul, hG]
      rcases r.support.eq_empty_or_nonempty with h0 | ⟨W₀, hW₀⟩
      · exact Finset.sum_eq_zero fun W hW => absurd hW (by rw [h0]; simp)
      set K := (Finset.univ.erase f₀).noncommProd
        (fun f => faceFactor φ₀ f ((h f).webPart W₀))
        (pairwise_commute_faceFactor φ₀ (fun f => (h f).webPart W₀) _) with hK
      have hlin : (ofTriangle τ () (fun _ => rfl) w f₀) (φ₀ (RingQuot.mkAlgHom R
          (Skein.statedSLnSkeinRel n o' R (w ^ n)) (Finsupp.linearCombination R (FreeAlgebra.ι R)
            (Finsupp.mapDomain (h f₀).webPart r)))) * K = 0 := by
        rw [RingQuot.mkAlgHom_rel R (s := Skein.statedSLnSkeinRel n o' R (w ^ n))
          (.inr (.inl ⟨_, hm, rfl, rfl⟩)), map_zero, map_zero, map_zero, zero_mul]
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, map_finsuppSum,
        map_finsuppSum, map_finsuppSum, Finsupp.sum, Finset.sum_mul] at hlin
      refine Eq.trans (Finset.sum_congr rfl fun W hW => ?_) hlin
      have hsplit : faceProd φ₀ (fun f => (h f).webPart W) =
          faceFactor φ₀ f₀ ((h f₀).webPart W) * K := by
        rw [hK, faceProd, ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ f₀) _
          (pairwise_commute_faceFactor φ₀ (fun f => (h f).webPart W) _)]
        refine congrArg _ (Finset.noncommProd_congr rfl (fun f hf => ?_) _)
        rw [hsame f (Finset.ne_of_mem_erase hf) W hW W₀ hW₀]
      simp only [comp_apply, map_smul, smul_mul_assoc, hsplit]
      rfl
    · rw [hG, map_one, faceProd, Finset.noncommProd_eq_pow_card _ _ _ 1, one_pow]
      intro f _
      rw [faceFactor, (h f).webPart_empty]
      exact (congrArg _ (congrArg φ₀ ((RingQuot.mkAlgHom_rel R
        (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)))).trans
          ((congrArg _ (map_one φ₀)).trans (map_one _))
    · rw [map_mul, hG, hG, hG]
      refine (Finset.noncommProd_mul_distrib (fun f => faceFactor φ₀ f ((h f).webPart W₁))
        (fun f => faceFactor φ₀ f ((h f).webPart W₂))
        (pairwise_commute_faceFactor φ₀ (fun f => (h f).webPart W₁) _)
        (pairwise_commute_faceFactor φ₀ (fun f => (h f).webPart W₂) _)
        fun f _ g _ hfg => commute_ofTriangle τ () (fun _ => rfl) w hfg _ _).symm.trans ?_
      refine Finset.noncommProd_congr rfl (fun f _ => ?_) _
      show faceFactor φ₀ f ((h f).webPart W₁) * faceFactor φ₀ f ((h f).webPart W₂) = _
      unfold faceFactor
      rw [← map_mul, ← map_mul]
      refine congrArg _ (congrArg φ₀ ?_)
      exact (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R
        (.inr (.inr (.inr ⟨_, _, _, (h f).isStack_webPart hW, rfl, rfl⟩))))
  exact ⟨RingQuot.liftAlgHom R ⟨G, rel⟩, fun W =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R G _ _).trans (hG W)⟩

end Parts

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [ChartedSpace (EuclideanHalfSpace 2) S] [Fintype F] in
/-- Different faces of a disjoint union of triangles are disjoint and the faces cover. -/
theorem disjoint_range_of_injective (hχ : lam.IsFaceMapFamily τ χ)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    (∀ f g, f ≠ g → Disjoint (range (χ f)) (range (χ g))) ∧ ∀ x, ∃ f, x ∈ range (χ f) := by
  refine ⟨fun f g hfg => disjoint_left.2 ?_, fun x => ?_⟩
  · rintro _ ⟨d, rfl⟩ ⟨d', hd'⟩
    obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d
    obtain ⟨y, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d'
    rw [hχ, hχ] at hd'
    exact hfg ((IdealTriangulation.faceMap_eq_faceMap_iff_of_injective hinj).1 hd').1.symm
  · obtain ⟨f, y, rfl⟩ := lam.exists_faceMap_eq x
    exact ⟨f, τ.faceMap () y, hχ f y⟩

/-- **The trace of a disjoint union of triangles.**  It exists and is homogeneous. -/
theorem exists_isCutTrace_of_injective (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) (hχ : lam.IsFaceMapFamily τ χ)
    (hφ₀ : IsTriangleHomogeneous φ₀) :
    ∃ Φ : Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R] Skein.QuantumTorus R w (faceForm n F),
      IsCutTrace φ₀ lam χ Φ ∧ IsHomogeneous lam w Φ := by
  classical
  obtain ⟨c, hc⟩ := lam.exists_forall_faceMap_eq_of_injective τ hinj
  have h := fun f => hχ.isSummand_of_injective hlam hτ hinj hc f
  obtain ⟨hdisj, hcover⟩ := disjoint_range_of_injective hχ hinj
  obtain ⟨Φ, hΦ⟩ := exists_algHom_faceProd_webPart h hdisj hcover φ₀
  refine ⟨Φ, fun W _ => ?_, fun W _ nC nE cc e s hp hf hv hs => ?_⟩
  · rw [hΦ, faceLifts_eq_singleton h hdisj, finsum_mem_singleton]
  rw [hΦ]
  refine Submodule.span_mono (image_mono ?_) (faceProd_mem_span φ₀ _
    (fun f => {a | ∀ (k : Fin 3) (b : SmallVertex n), (b.1 (k + 2) : ℕ) = 0 →
      a b = endSum lam e s f k b}) fun f => ?_)
  · exact fun x hx => ⟨fun f g k l b d hne he _ _ _ => absurd (hinj he) hne,
      fun f k b _ hb => hx f k b hb⟩
  obtain ⟨kC, eC, heC, hmC, hsC⟩ := Skein.exists_enumeration_of_isClopen
    (g := fun i t => (cc i t).proj)
    (fun i => (contMDiffOn_univ.1 (hp.1 i).1.1).continuous) (h f).isClopen_range_prodMap
  obtain ⟨kE, eE, heE, hmE, hsE⟩ := Skein.exists_enumeration_of_isClopen_on
    (g := fun i t => (e i t).proj) isPreconnected_Icc
    (fun i => (hp.2.1 i).1.1.continuousOn) (h f).isClopen_range_prodMap
  have hU := hφ₀ ((h f).webPart W) kC kE _ _ (fun i => s (eE i))
    ((h f).isWebParam_retract hp heC heE hmC hmE hsE)
    (by rw [(h f).webPart_frames, hf]; exact ((h f).webFrames_retract hp hmC hmE hsC hsE).symm)
    (by rw [(h f).webPart_vertices, hv]
        exact ((h f).webVertices_webStates_retract hmE hsE s).1.symm)
    (by funext l
        rw [(h f).webPart_states, hs]
        exact (congrFun ((h f).webVertices_webStates_retract hmE hsE s).2 l).symm)
  have hsum : ∀ k b, endSum τ
        (fun i => Skein.IsSummand.retractCurve c (e (eE i))) (fun i => s (eE i))
      () k b = endSum lam e s f k b := by
    intro k b
    have himg := hχ.image_edgeSet f k
    have hend : ∀ y : Fin kE × Bool, Prod.map (χ f) id
        (Skein.endFrame (fun i => Skein.IsSummand.retractCurve c (e (eE i))) y).proj =
          (Skein.endFrame e (eE y.1, y.2)).proj := fun y =>
      (h f).prodMap_retraction (hmE y.1 _ (Skein.endTime_mem_Icc y.2))
    refine Finset.sum_bij (fun y _ => (eE y.1, y.2)) (fun y hy => Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩) (fun y _ y' _ he => Prod.ext (heE (congrArg Prod.fst he))
        (congrArg Prod.snd he :)) (fun x hx => ?_) fun y _ => rfl
    · rw [← hend, ← himg]
      exact mem_image_of_mem _ (Finset.mem_filter.1 hy).2
    · have hxE := (Finset.mem_filter.1 hx).2
      rw [← himg] at hxE
      obtain ⟨d, hd, hdx⟩ := hxE
      obtain ⟨l, hl⟩ := hsE x.1 _ (Skein.endTime_mem_Icc x.2)
        ⟨(d, (Skein.endFrame e x).proj.2), Prod.ext hdx rfl⟩
      refine ⟨(l, x.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Prod.ext hl rfl⟩
      have h1 := hend (l, x.2)
      rw [show (eE l, x.2) = x from Prod.ext hl rfl] at h1
      have h2 : (Skein.endFrame (fun i => Skein.IsSummand.retractCurve c (e (eE i)))
          (l, x.2)).proj.1 = d := (h f).injective ((congrArg Prod.fst h1).trans hdx.symm)
      rw [h2]
      exact hd
  have himage := Submodule.apply_mem_span_image_of_mem_span
    (ofTriangle τ () (fun _ => rfl) w f).toLinearMap hU
  refine Submodule.span_mono ?_ himage
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨_, ⟨fun b => a (τ.smallVertex () b), fun k b hb => ?_, rfl⟩,
    (ofTriangle_e τ () (fun _ => rfl) w f a).symm⟩
  rw [← hsum]
  exact ha k b hb

omit [IsManifold (𝓡∂ 2) ∞ S] [ChartedSpace (EuclideanHalfSpace 2) S] [Fintype F] in
/-- The monomials of a face of a disjoint union of triangles, in the torus of the faces. -/
theorem faceExponent_triangleExponent (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (f : F) (k : SmallVertex n → ℤ) :
    faceExponent n lam (Skein.triangleExponent lam f k) = singleFace f k := by
  classical
  funext ⟨g, b⟩
  rw [faceExponent_apply]
  simp only [Skein.triangleExponent]
  by_cases hg : g = f
  · subst hg
    rw [singleFace_self, Finset.sum_eq_single b]
    · simp
    · exact fun b' _ hb' => if_neg fun he =>
        hb' ((lam.smallVertex_eq_iff_of_injective hinj).1 he).2
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [singleFace_of_ne hg]
    exact Finset.sum_eq_zero fun b' _ => if_neg fun he =>
      hg ((lam.smallVertex_eq_iff_of_injective hinj).1 he).1.symm

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The monomial of a face, read through the triangle. -/
theorem toFaceTorus_e_triangleExponent (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (f : F) (k : SmallVertex n → ℤ) :
    toFaceTorus n lam w (Skein.QuantumTorus.e w (lam.nForm n) (Skein.triangleExponent lam f k)) =
      ofTriangle (R := R) τ () (fun _ => rfl) w f
        (Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () k)) := by
  classical
  rw [toFaceTorus_e, ofTriangle_e, faceExponent_triangleExponent hinj]
  refine congrArg _ (congrArg (singleFace f) (funext fun b => ?_))
  simp only [Skein.triangleExponent]
  rw [Finset.sum_eq_single b]
  · simp
  · exact fun b' _ hb' => if_neg fun he => hb'
      (τ.smallVertex_injective (IdealTriangulation.side_unit_injective τ) he)
  · exact fun h => absurd (Finset.mem_univ b) h

omit [Fintype F] in
/-- The part of a simple arc is a simple arc. -/
theorem isSimpleArc_webPart {f : F} (h : Skein.IsSummand o' o (χ f) c)
    {W : Skein.FramedWeb (𝓡∂ 2) S n}
    {A B : Set D} {s t : Fin n} (hW : W.IsSimpleArc (χ f '' A) (χ f '' B) s t) :
    (h.webPart W).IsSimpleArc A B s t ∧ W.carrier ⊆ range (χ f) ×ˢ univ := by
  obtain ⟨γ, hp, hf, hv, hs, h0, h1, hi, hvert⟩ := hW
  have hrange : ∀ r ∈ Icc (0 : ℝ) 1, (γ r).proj ∈ range (Prod.map (χ f) (id : ℝ → ℝ)) := by
    obtain ⟨d, -, hd⟩ := h0
    exact fun r hr => (isPreconnected_Icc.image _ (hp.2.1 0).1.1.continuousOn).subset_isClopen
      h.isClopen_range_prodMap ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩,
        ⟨(d, (γ 0).proj.2), Prod.ext hd rfl⟩⟩ ⟨r, hr, rfl⟩
  have hback : ∀ r ∈ Icc (0 : ℝ) 1, χ f (c (γ r).proj.1) = (γ r).proj.1 := fun r hr =>
    congrArg Prod.fst (h.prodMap_retraction (hrange r hr))
  refine ⟨?_, fun p hpW => ?_⟩
  · have hmC : ∀ (i : Fin 0) (t : ℝ),
        ((Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) i t).proj ∈
          range (Prod.map (χ f) (id : ℝ → ℝ)) := fun i => i.elim0
    have hsE : ∀ (i : Fin 1), ∀ t ∈ Icc (0 : ℝ) 1, ((fun _ : Fin 1 => γ) i t).proj ∈
        range (Prod.map (χ f) (id : ℝ → ℝ)) → ∃ l, id l = i := fun i _ _ _ => ⟨i, rfl⟩
    have hpar := h.isWebParam_retract hp (eC := (id : Fin 0 → Fin 0)) injective_id injective_id
      hmC (fun _ => hrange) hsE
    have helim : (fun i : Fin 0 => Skein.IsSummand.retractCurve c
        ((Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (id i))) =
        Fin.elim0 := funext fun i => i.elim0
    rw [helim] at hpar
    refine ⟨Skein.IsSummand.retractCurve c γ, hpar, ?_, ?_, ?_, ?_, ?_, fun r hr r' hr' he => ?_,
      fun r hr => ?_⟩
    · rw [h.webPart_frames, hf, ← h.webFrames_retract hp (eC := (id : Fin 0 → Fin 0)) hmC
        (fun _ => hrange) (fun i => i.elim0) hsE, helim]
    · rw [h.webPart_vertices, hv]
      exact (h.webVertices_webStates_retract (fun _ => hrange) hsE
        (fun (_ : Fin 1) b => bif b then t else s)).1.symm
    · funext l
      rw [h.webPart_states, hs]
      exact (congrFun (h.webVertices_webStates_retract (fun _ => hrange) hsE
        (fun (_ : Fin 1) b => bif b then t else s)).2 l).symm
    · obtain ⟨d, hd, he⟩ := h0
      show c (γ 0).proj.1 ∈ A
      rwa [← he, h.leftInverse]
    · obtain ⟨d, hd, he⟩ := h1
      show c (γ 1).proj.1 ∈ B
      rwa [← he, h.leftInverse]
    · exact hi hr hr' ((hback r hr).symm.trans ((congrArg (χ f) he).trans (hback r' hr')))
    · obtain ⟨ρ, hρ, hg⟩ := hvert r hr
      refine ⟨ρ, hρ, ?_⟩
      show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map c (id : ℝ → ℝ))
        (γ r).proj (γ r).2 = _
      rw [hg, mfderiv_prodMap (h.contMDiff_retraction.mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
      exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) c (γ r).proj.1)) rfl
  · rcases (Skein.FramedWeb.mem_carrier_iff_of_frames_eq hf).1 hpW with
      ⟨i, -⟩ | ⟨j, r, hr, rfl⟩
    · exact i.elim0
    · exact ⟨⟨_, hback r hr⟩, trivial⟩

/-- **The triangle map on each triangle.**  A homomorphism into the torus of a disjoint union of
triangles which becomes a cut trace in the torus of the faces is the triangle map on each. -/
theorem isSLnTriangleMap_of_isCutTrace (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hχ : lam.IsFaceMapFamily τ χ) (hφ : Skein.IsSLnTriangleMap w τ () φ₀)
    {T : Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R] Skein.FockGoncharovTorus R w lam n}
    (hT : IsCutTrace φ₀ lam χ ((toFaceTorus n lam w).comp T)) (f : F) :
    Skein.IsSLnTriangleMap w lam f T := by
  classical
  obtain ⟨c, hc⟩ := lam.exists_forall_faceMap_eq_of_injective τ hinj
  have h := fun f => hχ.isSummand_of_injective hlam hτ hinj hc f
  obtain ⟨hdisj, -⟩ := disjoint_range_of_injective hχ hinj
  have key : ∀ (A B : Fin 3) (s t : Fin n) (W : Skein.FramedWeb (𝓡∂ 2) S n),
      W.IsSimpleArc (lam.edgeSet (lam.side f A)) (lam.edgeSet (lam.side f B)) s t →
      ((h f).webPart W).IsSimpleArc (τ.edgeSet (τ.side () A)) (τ.edgeSet (τ.side () B)) s t ∧
        toFaceTorus n lam w (T (Skein.StatedSLnSkein.mk o R (w ^ n) W)) =
          ofTriangle τ () (fun _ => rfl) w f
            (φ₀ (Skein.StatedSLnSkein.mk o' R (w ^ n) ((h f).webPart W))) := by
    intro A B s t W hW
    rw [← hχ.image_edgeSet, ← hχ.image_edgeSet] at hW
    obtain ⟨harc, hsub⟩ := isSimpleArc_webPart (h f) hW
    have htr : W.IsTransverse lam.interiorEdgeSet := by
      rw [lam.interiorEdgeSet_eq_empty hinj]
      obtain ⟨nC, nE, cc, e, st, hp, hf, hv, hs⟩ := W.exists_param
      exact ⟨nC, nE, cc, e, st, hp, hf, hv, hs, ⟨fun _ h => h.elim, fun _ _ h => h.elim,
        fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩⟩
    refine ⟨harc, (hT W htr).trans ?_⟩
    rw [faceLifts_eq_singleton h hdisj, finsum_mem_singleton, faceProd,
      ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ f) _
        (pairwise_commute_faceFactor φ₀ (fun g => (h g).webPart W) _)]
    refine (congrArg _ ((Finset.noncommProd_eq_pow_card _ _ _ 1 ?_).trans (one_pow _))).trans
      (mul_one _)
    intro g hg
    have hempty : (h g).webPart W = ∅ := by
      have hfr : ((h g).webPart W).frames = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
        rw [(h g).webPart_frames] at hx
        exact disjoint_left.1 (hdisj g f (Finset.ne_of_mem_erase hg)) (mem_range_self x.1.1)
          (hsub ⟨_, hx, rfl⟩).1
      refine Skein.FramedWeb.ext hfr ?_
        (funext fun k => ((h g).webPart W).states_eq_empty_of_frames_eq_empty hfr k)
      obtain ⟨nC, nE, cc, e, st, -, hf', hv', -⟩ := ((h g).webPart W).exists_param
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      rw [hv'] at hp
      obtain ⟨-, x, hx⟩ := hp
      have hxc := Skein.FramedWeb.endFrame_mem_carrier hf' x
      rw [Skein.FramedWeb.carrier, hfr, image_empty] at hxc
      exact hxc
    have hone : Skein.StatedSLnSkein.mk o' R (w ^ n) (∅ : Skein.FramedWeb (𝓡∂ 2) D n) = 1 :=
      (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
    rw [faceFactor, hempty, hone, map_one, map_one]
  replace hφ := (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 hφ).2.2
  refine FurtherNotions.SLnTriangleMap.iff_hasArcValues.2 ⟨hlam, hinj, fun a s t W => ?_⟩
  constructor <;> intro hW
  · obtain ⟨harc, he⟩ := key a (a + 2) s t W hW
    refine toFaceTorus_injective lam w (he.trans ?_)
    rw [(hφ a s t _).1 harc]
    simp only [Skein.slnCornerValue]
    split_ifs
    · simp only [map_sum, toFaceTorus_e_triangleExponent (τ := τ) hinj]
    · simp only [map_zero]
  · obtain ⟨harc, he⟩ := key (a + 2) a t s W hW
    refine toFaceTorus_injective lam w (he.trans ?_)
    rw [(hφ a s t _).2 harc]
    simp only [Skein.slnReverseCornerValue]
    split_ifs
    · simp only [map_sum, toFaceTorus_e_triangleExponent (τ := τ) hinj]
    · simp only [map_zero]

end SLnTriangle
