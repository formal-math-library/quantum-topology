/-
The signs of the common points of two tori under maps of surfaces that keep the crossings.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StatementNotions.SignedStepMap.TorusSigns

/-!
# Signs of common points of two tori and maps of surfaces

A map of surfaces that carries the circles of two diagrams to one another and keeps the signs of
their crossings carries common points of the two tori to common points whose signs are the old ones
times one sign.  Biholomorphic maps are such maps, and so is the identity of an embedded surface
with two complex structures.

## Main definitions

* `StatementNotions.TorusSigns.KeepsCrossings`: maps that keep circles and the signs of crossings.

## Main results

* `StatementNotions.TorusSigns.KeepsCrossings.of_piece`: biholomorphic maps.
* `StatementNotions.TorusSigns.KeepsCrossings.of_inclusion`: identities of embedded surfaces.
* `StatementNotions.TorusSigns.exists_torusSign_of_carries`: the signs of carried common points.
* `StatementNotions.TorusSigns.exists_torusSign_of_cons`: the same with a crossing of two new circles
  added.
-/

noncomputable section

namespace StatementNotions.TorusSigns

open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
  HeegaardFloer.MaslovParity FloerAnalysis
open SymmetricProductSpace (mk mk_eq_mk_iff)
open scoped ComplexConjugate Manifold ContDiff

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d d' : ℕ}
  {a b : Fin d → Circle → S} {g : S → S'}

/-- The map `g` carries the circles `a` and `b` to circles that cross with the same signs. -/
structure KeepsCrossings (g : S → S') (a b : Fin d → Circle → S) : Prop where
  left : IsCurveFamily fun k => g ∘ a k
  right : IsCurveFamily fun k => g ∘ b k
  crosses : Crosses (fun k => g ∘ a k) fun k => g ∘ b k
  lineSign_eq : ∀ i j s t, a i s = b j t →
    lineSign (velocity (g ∘ a i) s) (velocity (g ∘ b j) t) =
      lineSign (velocity (a i) s) (velocity (b j) t)

section Piece

variable {e : OpenPartialHomeomorph S S'} (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
include he

/-- The inverse of a biholomorphic piece is holomorphic. -/
theorem mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
  RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target he
    e.bijOn ⟨fun _ hx => e.left_inv hx, fun _ hy => e.right_inv hy⟩ e.continuousOn_symm

/-- The images of smoothly embedded circles under a biholomorphic piece. -/
theorem isCurveFamily_piece (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hd : Pairwise (onFun Disjoint (range ∘ a))) (hs : ∀ i s, a i s ∈ e.source) :
    IsCurveFamily fun k => e ∘ a k := by
  have hv := (Diag.isCurveFamily_of_isSmoothEmbedding ha hd).velocity_ne_zero
  have he' := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_source he
  refine ⟨fun k s t h => (ha k).isEmbedding.injective (e.injOn (hs k s) (hs k t) h),
    fun i j hij => ?_, fun k => ?_, fun k s => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact disjoint_left.1 (hd hij) ⟨s, rfl⟩ ⟨t, e.injOn (hs j t) (hs i s) ht⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ) :=
      (ha k).contMDiff.comp contMDiff_circleExp
    exact (he'.comp_contMDiff h1 fun θ => hs k _).of_le (by exact_mod_cast le_top)
  · obtain ⟨z, hz, h⟩ := BorderedFloer.Gluing.exists_mul_velocity_comp e he
      (mdifferentiableOn_symm he) (hs k s)
    show velocity (e ∘ a k) s ≠ 0
    rw [h _ _ rfl ((ha k).contMDiff s)]
    exact mul_ne_zero hz (hv k s)

/-- **Biholomorphic pieces** keep crossings. -/
theorem KeepsCrossings.of_piece (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hda : Pairwise (onFun Disjoint (range ∘ a))) (hdb : Pairwise (onFun Disjoint (range ∘ b)))
    (hab : Crosses a b) (hsa : ∀ i s, a i s ∈ e.source) (hsb : ∀ i s, b i s ∈ e.source) :
    KeepsCrossings e a b := by
  refine ⟨isCurveFamily_piece he ha hda hsa, isCurveFamily_piece he hb hdb hsb,
    fun i j s t h => ?_, fun i j s t h => ?_⟩
  · have hst := e.injOn (hsa i s) (hsb j t) h
    obtain ⟨z, hz, hv⟩ := BorderedFloer.Gluing.exists_mul_velocity_comp e he
      (mdifferentiableOn_symm he) (hsa i s)
    show (conj (velocity (e ∘ a i) s) * velocity (e ∘ b j) t).im ≠ 0
    rw [hv _ _ rfl ((ha i).contMDiff s), hv _ _ hst.symm ((hb j).contMDiff t), map_mul,
      mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
    exact mul_ne_zero (Complex.normSq_pos.2 hz).ne' (hab i j s t hst)
  · obtain ⟨z, hz, hv⟩ := BorderedFloer.Gluing.exists_mul_velocity_comp e he
      (mdifferentiableOn_symm he) (hsa i s)
    rw [hv _ _ rfl ((ha i).contMDiff s), hv _ _ h.symm ((hb j).contMDiff t), lineSign, lineSign,
      mul_div_mul_left _ _ hz]

end Piece

/-- **The identity of an embedded surface** with two complex structures keeps crossings. -/
theorem KeepsCrossings.of_inclusion {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} (hg : D'.genus = D.genus)
    (hl : D'.lowerBody = D.lowerBody) (hu : D'.upperBody = D.upperBody)
    {h : D.Surface → D'.Surface} (hh : D'.inclusion ∘ h = D.inclusion) :
    KeepsCrossings h D.lower D.upper := by
  have hs : IsSurfaceComplexStructure o D.genus D.lowerBody D.upperBody D'.inclusion := by
    rw [← hg, ← hl, ← hu]
    exact D'.isDiagram.complexStructure
  have hc : ∀ c : Circle → D.Surface, D'.inclusion ∘ (h ∘ c) = D.inclusion ∘ c := fun c => by
    rw [← comp_assoc, hh]
  obtain ⟨h1, h2, h3⟩ := DiagramClasses.isCurveFamily_and_crosses
    { D.isDiagram with complexStructure := hs } (a := fun i => h ∘ D.lower i)
    (b := fun i => h ∘ D.upper i) fun i u => ⟨congrFun (hc _) u, congrFun (hc _) u⟩
  obtain ⟨h4, h5, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  refine ⟨h1, h2, h3, fun i j s t hst => ?_⟩
  obtain ⟨ε, hε⟩ := D.isDiagram.exists_crossing i j s t (congrArg D.inclusion hst)
  rw [FloerTheory.SignedRectangles.lineSign_eq (D.isDiagram.complexStructure.frame _ _ s t ε
    (h4.velocity_ne_zero i s) (h5.velocity_ne_zero j t) hε)]
  refine FloerTheory.SignedRectangles.lineSign_eq (hs.frame _ _ s t ε (h1.velocity_ne_zero i s)
    (h2.velocity_ne_zero j t) ?_)
  rwa [hc, hc]

omit [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- The image of a point of a torus is a point of the torus of the images. -/
theorem mk_comp_mem_torus {p : Fin d → S} (hp : mk p ∈ torus fun k => range (a k)) (g : S → S') :
    mk (g ∘ p) ∈ torus fun k => range (g ∘ a k) := by
  obtain ⟨q, hq, h⟩ := hp
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 h
  refine ⟨g ∘ q, fun k => ?_, (mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩⟩
  obtain ⟨s, hs⟩ := hq k
  exact ⟨s, congrArg g hs⟩

omit [RiemannSurface S] in
/-- Families of disjoint circles with the same images have equally many members. -/
theorem eq_of_range_eq {a' : Fin d' → Circle → S} (ha : IsCurveFamily a) (ha' : IsCurveFamily a')
    (h : range (range ∘ a) = range (range ∘ a')) : d' = d := by
  have key : ∀ {n : ℕ} {c : Fin n → Circle → S}, IsCurveFamily c → Injective (range ∘ c) :=
    fun hc i j hij => by
      by_contra hne
      have h1 := hc.disjoint hne
      rw [onFun, hij, disjoint_self] at h1
      exact (range_nonempty _).ne_empty h1
  obtain ⟨τ, -⟩ := FloerTheory.NaturalityStabilisation.exists_equiv_of_range_eq (key ha) (key ha')
    h.symm
  simpa using Fintype.card_congr τ

omit [RiemannSurface S] in
/-- A family of circles with one more circle that is disjoint from them. -/
theorem isCurveFamily_cons {c : Circle → S} (hc : IsCurveFamily fun _ : Fin 1 => c)
    (ha : IsCurveFamily a) (h : ∀ i s t, c s ≠ a i t) :
    IsCurveFamily (Fin.cons c a : Fin (d + 1) → Circle → S) := by
  have hd : ∀ i, Disjoint (range c) (range (a i)) := fun i => disjoint_left.2 (by
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact h i s t ht.symm)
  refine ⟨Fin.cases (hc.injective 0) ha.injective, fun i j => ?_,
    Fin.cases (hc.contMDiff 0) ha.contMDiff, Fin.cases (hc.velocity_ne_zero 0) ha.velocity_ne_zero⟩
  refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => hd j) j) (fun i => ?_) i
  exact Fin.cases (fun _ => (hd i).symm)
    (fun j hij => ha.disjoint fun h => hij (congrArg Fin.succ h)) j

variable {a' b' : Fin d' → Circle → S'} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (ha' : IsCurveFamily a') (hb' : IsCurveFamily b') (hk : KeepsCrossings g a b)
include ha hb ha' hb' hk

omit [RiemannSurface S] in
/-- **The signs of carried common points** are the old ones times one sign. -/
theorem exists_torusSign_of_carries
    (hra : (range fun i => range (g ∘ a i)) = range (range ∘ a'))
    (hrb : (range fun i => range (g ∘ b i)) = range (range ∘ b')) :
    ∃ C : ℤˣ, ∀ x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k), ∀ x',
      Carries g x x' → torusSign a' b' x' = C * torusSign a b x := by
  obtain rfl := eq_of_range_eq hk.left ha' hra
  obtain ⟨C, hC⟩ := TorusSigns.exists_torusSign_eq hk.left ha' hk.right hb' hk.crosses hra.symm
    hrb.symm
  refine ⟨C, ?_⟩
  rintro x hx _ ⟨p, σ, rfl, rfl⟩
  have e : mk (g ∘ p ∘ σ) = mk (g ∘ p) := ((mk_eq_mk_iff (g ∘ p) (g ∘ p ∘ σ)).2 ⟨σ, rfl⟩).symm
  rw [e, hC _ ⟨mk_comp_mem_torus hx.1 g, mk_comp_mem_torus hx.2 g⟩,
    torusSign_comp ha hb hk.left hk.right hk.lineSign_eq hx]

omit [RiemannSurface S] in
/-- **The signs of common points with a crossing of two new circles added** are the old ones times
one sign. -/
theorem exists_torusSign_of_cons (hd : d' = d + 1) {c c' : Circle → S'}
    (hga : IsCurveFamily (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S'))
    (hgb : IsCurveFamily (Fin.cons c' fun k => g ∘ b k : Fin (d + 1) → Circle → S'))
    (hgab : Crosses (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S')
      (Fin.cons c' fun k => g ∘ b k : Fin (d + 1) → Circle → S')) {s t : Circle} (hst : c s = c' t)
    (hra : range (range ∘ a') = insert (range c) (range fun i => range (g ∘ a i)))
    (hrb : range (range ∘ b') = insert (range c') (range fun i => range (g ∘ b i))) :
    ∃ C : ℤˣ, ∀ p : Fin d → S, mk p ∈ torus (fun k => range (a k)) ∩ torus (fun k => range (b k)) →
      ∀ σ : Fin d' ≃ Option (Fin d),
        torusSign a' b' (mk fun i => (σ i).elim (c s) fun k => g (p k)) =
          C * torusSign a b (mk p) := by
  subst hd
  have hcons : ∀ (c : Circle → S') (a : Fin d → Circle → S),
      range (range ∘ (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S')) =
        insert (range c) (range fun i => range (g ∘ a i)) := fun c a => by
    rw [show (range ∘ (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S')) =
      (Fin.cons (range c) fun i => range (g ∘ a i) : Fin (d + 1) → Set S') from
        funext fun i => Fin.cases rfl (fun _ => rfl) i, Fin.range_cons]
  obtain ⟨C, hC⟩ := TorusSigns.exists_torusSign_eq hga ha' hgb hb' hgab (hra.trans (hcons c a).symm)
    (hrb.trans (hcons c' b).symm)
  refine ⟨C * lineSign (velocity c s) (velocity c' t), fun p hp σ => ?_⟩
  have e : mk (fun i => (σ i).elim (c s) fun k => g (p k)) =
      mk (Fin.cons (c s) (g ∘ p) : Fin (d + 1) → S') := by
    refine ((mk_eq_mk_iff _ _).2 ⟨σ.trans (finSuccEquiv d).symm, funext fun i => ?_⟩).symm
    cases h : σ i <;> simp [h]
  have hmem : ∀ {c : Circle → S'} {a : Fin d → Circle → S} {u : Circle},
      mk p ∈ torus (fun k => range (a k)) → c u = c' t →
      mk (Fin.cons (c' t) (g ∘ p) : Fin (d + 1) → S') ∈
        torus fun k => range ((Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S') k) := by
    rintro c a u ⟨q, hq, h⟩ hu
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 h
    refine ⟨Fin.cons (c' t) (g ∘ q), fun k => ?_, ?_⟩
    · refine Fin.cases ⟨u, hu⟩ (fun k => ?_) k
      obtain ⟨w, hw⟩ := hq k
      exact ⟨w, congrArg g hw⟩
    · refine (mk_eq_mk_iff _ _).2 ⟨Equiv.Perm.decomposeFin.symm (0, σ), funext fun j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
      · simp [Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [e, hst, hC _ ⟨hmem hp.1 hst, hmem hp.2 rfl⟩, ← hst,
    torusSign_cons ha hb hga hgb hk.lineSign_eq hst hp, mul_assoc]

end StatementNotions.TorusSigns

end
