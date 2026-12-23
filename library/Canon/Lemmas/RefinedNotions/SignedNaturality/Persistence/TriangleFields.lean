/-
Fields that change a representative of a triangle to frames for a moving complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.AdaptedFields
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.TriangleFill
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.TriangleFrames

/-!
# Adapted fields on the triangle

Diffeomorphisms that move with a parameter carry three tori to others, and frames of the image tori
move with them.  A framed representative of a class of triangles, carried by the diffeomorphisms, is
changed to framed representatives for the frames of the image tori.  The field of the change depends
continuously on the parameter, stands still near the corners, and near the first parameter it is
invertible.

## Main definitions

* `RefinedNotions.AreMovingTriples`: frames of three tori that move.

## Main results

* `RefinedNotions.AreMovingTriples.exists_fields`: the fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation FarFloer.Sutured FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint IsOverTriangle)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {Y : ℝ → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace (Fin d → ℂ) (Y a)]
  [∀ a, IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Y a)] {Tα' Tβ' Tγ' : ∀ a, Set (Y a)}

/-- The frames `F' a` of the images of three subsets under the diffeomorphisms `Φ a` move with them
by the matrices `A a`, `B a` and `C a`. -/
structure AreMovingTriples
    (Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a) (F : FramedTriple (d := d) Tα Tβ Tγ)
    (F' : ∀ a, FramedTriple (d := d) (Tα' a) (Tβ' a) (Tγ' a))
    (A B C : ℝ → X → Matrix (Fin d) (Fin d) ℝ) (t₀ : ℝ) : Prop where
  ab : AreMovingFrames Φ F.ab (fun a => (F' a).ab) A B t₀
  bc : AreMovingFrames Φ F.bc (fun a => (F' a).bc) B C t₀
  ac : AreMovingFrames Φ F.ac (fun a => (F' a).ac) A C t₀

variable {Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {F' : ∀ a, FramedTriple (d := d) (Tα' a) (Tβ' a) (Tγ' a)}
  {A B C : ℝ → X → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x y v : X} {r : StripRep d X} {k : ℤ} {R : ℝ}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- The structures read in the frame of a representative depend continuously on the parameter. -/
theorem continuousOn_lead_triangle (hr : IsOverTriangle r K₀ ψ)
    (hKc : ∀ z : X, ContinuousOn (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) z b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target))) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => lead r (K q.1) q.2) (univ ×ˢ triangleStrip) := by
  rintro ⟨a, p⟩ ⟨-, hp⟩
  obtain ⟨Tδ, w, ι, φ, hι, hev, -⟩ := exists_window hr hp
  have h := continuousOn_lead_family (r := fun _ => reparam r ι) (g := fun _ : ℝ => (0 : ℝ))
    (K := univ) continuousOn_const (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hι)
    (isContinuousFamily_const hι) hKc
  have e : (fun q : ℝ × (ℝ × ℝ) => lead r (K q.1) q.2) =ᶠ[𝓝 (a, p)]
      fun q => lead (reparam r ι) (K q.1) q.2 := by
    filter_upwards [continuousAt_snd.eventually hev] with q hq
    show _ = (r.coframe (ι q.2)).comp
      ((GLUB.flatPath (K q.1) q.2.1 (r.map (ι q.2))).comp (r.frame (ι q.2)))
    rw [show ι q.2 = q.2 from hq]
    rfl
  exact ((h (a, p) ⟨mem_univ _, hp.1⟩).mono
    (prod_mono subset_rfl fun _ h => h.1)).congr_of_eventuallyEq (nhdsWithin_le_nhds e)
      e.self_of_nhds

/-- A representative that lies over a class for a complex family, carried by a diffeomorphism. -/
theorem exists_isOverTriangle_pushRep {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]
    (Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Z) {Sα Sβ Sγ : Set Z} (hα : Ψ '' Tα = Sα)
    (hβ : Ψ '' Tβ = Sβ) (hγ : Ψ '' Tγ = Sγ) (hr : IsOverTriangle r K₀ ψ) :
    ∃ K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) Z, IsOverTriangle (pushRep Ψ r) K'
      (SignedNaturality.triangleImage Ψ.toHomeomorph hα hβ hγ rfl rfl rfl ψ) :=
  ⟨fun z => NearlySymmetricTransport.transport Ψ (fun _ => K₀ z) 0,
    SignedNaturality.isOverTriangle_pushRep (fun z => NearlySymmetricTransport.intertwines_transport
      Ψ fun _ => K₀ z) hα hβ hγ rfl rfl rfl hr⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [∀ a, IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Y a)] in
/-- **At a corner** at which a representative stands still in a rotated frame the moving frames of
the two edges are joined by fields that carry `i` to the structures. -/
theorem isMovingField_end {z : X} {J : Set ℝ} {t₁ : ℝ} (ht₁ : t₁ ∈ J)
    {D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ} (hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J,
      r.map (s, t) = z ∧ r.frame (s, t) = D * TR.endRotation θ s)
    (hinv : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J,
      (pushRep (Φ a) r).frame (s, t) * (pushRep (Φ a) r).coframe (s, t) = 1 ∧
        (pushRep (Φ a) r).coframe (s, t) * (pushRep (Φ a) r).frame (s, t) = 1)
    {f g : ∀ a, Y a → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {θ' : ℝ → Fin d → ℝ} (hθ' : Continuous θ')
    (hθ : θ' t₀ = θ) (hg : ∀ a w, g a (Φ a z) w = f a (Φ a z) (TR.endRotation (θ' a) 1 w))
    (hc : Continuous fun a => edgeFrame (pushRep (Φ a) r) (f a) 0 (0, t₁))
    (h₁ : edgeFrame (pushRep (Φ t₀) r) (f t₀) 0 (0, t₁) = 1) :
    ∃ m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsMovingField t₀ (fun a s => frameStructure (pushRep (Φ a) r) (s, t₁)) (Icc 0 1) m ∧
      ∀ a, ∀ t ∈ J, edgeFrame (pushRep (Φ a) r) (f a) 0 (0, t) = m a 0 ∧
        edgeFrame (pushRep (Φ a) r) (g a) 1 (0, t) = m a 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          frameStructure (pushRep (Φ a) r) (s, t) = frameStructure (pushRep (Φ a) r) (s, t₁) ∧
          (pushRep (Φ a) r).frame (s, t) * m a s =
            (f a (Φ a z)).restrictScalars ℝ * TR.endRotation (θ' a) s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hq' a s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ J) : (pushRep (Φ a) r).map (s, t) = Φ a z ∧
      (pushRep (Φ a) r).frame (s, t) = diffeoDeriv (Φ a) z * D * TR.endRotation θ s := by
    obtain ⟨e1, e2⟩ := hq s hs t ht
    subst e1
    exact ⟨rfl, (congrArg (diffeoDeriv (Φ a) _ * ·) e2).trans (mul_assoc _ _ _).symm⟩
  have hE a := endField_spec (fun s hs => hinv a s hs t₁ ht₁) (fun s hs => (hq' a s hs t₁ ht₁).1)
    (fun s hs => (hq' a s hs t₁ ht₁).2) (hg a)
  have hst a s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ∈ J) :=
    frameStructure_eq_of_frame_eq (r := pushRep (Φ a) r) (p := (s, t)) (p' := (s, t₁))
      (hinv a s hs t ht).2 (hinv a s hs t₁ ht₁).1
      ((hq' a s hs t ht).1.trans (hq' a s hs t₁ ht₁).1.symm)
      ((hq' a s hs t ht).2.trans (hq' a s hs t₁ ht₁).2.symm)
  refine ⟨fun a => endField (pushRep (Φ a) r) (f a) t₁ θ (θ' a),
    ⟨(continuous_endField hc hθ').continuousOn, fun a => (contDiff_endField _ _ _ _).contDiffOn,
      fun a s hs => ((hE a).2.2 s hs).2, fun s _ => hθ ▸ endField_eq_one _ s h₁⟩, fun a t ht =>
    ⟨((hst a 0 h0 t ht).2 _).trans (hE a).1.symm, ((hst a 1 h1 t ht).2 _).trans (hE a).2.1.symm,
      fun s hs => ⟨(hst a s hs t ht).1, ?_⟩⟩⟩
  rw [← ((hE a).2.2 s hs).1, (hq' a s hs t ht).2, (hq' a s hs t₁ ht₁).2]

/-- Fields before and after the time zero are fields off it. -/
theorem IsMovingField.ite {S u w : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : IsMovingField t₀ S (Iio 0) u) (hw : IsMovingField t₀ S (Ioi 0) w) :
    IsMovingField t₀ S {0}ᶜ fun a t => if t < 0 then u a t else w a t := by
  refine ⟨?_, fun a t ht => ?_, fun a t ht => ?_, fun t ht => ?_⟩
  · rintro ⟨a, t⟩ ⟨-, ht⟩
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 ht) with h | h
    · refine ((hu.continuousOn.continuousAt (x := (a, t)) ((isOpen_univ.prod isOpen_Iio).mem_nhds
        ⟨mem_univ _, h⟩)).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds (x := (a, t)) ⟨mem_univ _, h⟩]
        with q hq
      exact (if_pos hq.2).symm
    · refine ((hw.continuousOn.continuousAt (x := (a, t)) ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        ⟨mem_univ _, h⟩)).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds (x := (a, t)) ⟨mem_univ _, h⟩]
        with q hq
      exact (if_neg (not_lt.2 (le_of_lt hq.2))).symm
  · rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 ht) with h | h
    · refine (((hu.contDiffOn a).contDiffAt (isOpen_Iio.mem_nhds h)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [isOpen_Iio.mem_nhds h] with q hq
      exact if_pos hq
    · refine (((hw.contDiffOn a).contDiffAt (isOpen_Ioi.mem_nhds h)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [isOpen_Ioi.mem_nhds h] with q hq
      exact if_neg (not_lt.2 (le_of_lt hq))
  · rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 ht) with h | h
    · simpa only [if_pos h] using hu.map_mulI a t h
    · simpa only [if_neg (not_lt.2 h.le)] using hw.map_mulI a t h
  · rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 ht) with h | h
    · exact (if_pos h).trans (hu.eq_one t h)
    · exact (if_neg (not_lt.2 h.le)).trans (hw.eq_one t h)

section Edges

variable (hK : ∀ a, Intertwines (Φ a) (K a) (complexPath d (Y a))) (hK₀ : K t₀ = complexPath d X)
  (hKc : ∀ z : X, ContinuousOn (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) z b.2)
    (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
  (hr : IsOverTriangle r K₀ ψ)
include hK hK₀ hKc hr

/-- **Moving frames along an edge**, read in the frame of a representative that has the first frame
there, carry `i` to the structures. -/
theorem isMovingField_edge {T : Set X} {T' : ∀ a, Set (Y a)}
    {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {f' : ∀ a, Y a → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {M : ℝ → X → Matrix (Fin d) (Fin d) ℝ} (hf : IsMovingFrame Φ T f f' M t₀)
    (hT : ∀ a, Φ a '' T = T' a) (hf' : ∀ a, ExtendsLocallyAlong (T' a) (f' a))
    (hb : ∀ a, ∀ q ∈ T' a, Function.Bijective (f' a q)) {c : ℝ} {I : Set ℝ}
    (hc : ∀ t ∈ I, IsEdgePoint Tα Tβ Tγ T (c, t))
    (hI : ∀ t ∈ I, ∀ w, r.frame (c, t) (Complex.I • w) = Complex.I • r.frame (c, t) w)
    (hfr : ∀ t ∈ I, ∀ w, r.frame (c, t) w = f (r.map (c, t)) w) :
    IsMovingField t₀ (fun a t => lead r (K a) (c, t)) I
      fun a t => edgeFrame (pushRep (Φ a) r) (f' a) c (0, t) := by
  have hp : ∀ t ∈ I, (c, t) ∈ triangleStrip := fun t ht => by
    rcases hc t ht with ⟨e, -⟩ | ⟨e, ht', -⟩ | ⟨e, ht', -⟩ <;> simp only at e <;> subst e
    exacts [⟨⟨by simp, mem_univ _⟩, by simp⟩, (edge_mem_triangleStrip (ne_of_lt ht')).1,
      (edge_mem_triangleStrip (ne_of_gt ht')).1]
  have hm : ∀ t ∈ I, r.map (c, t) ∈ T := fun t ht => map_mem_of_isEdgePoint hr (hp t ht) (hc t ht)
  choose L hL using fun a => exists_isOverTriangle_pushRep (Φ a) rfl rfl rfl hr
  have hedge a t (ht : t ∈ I) := edgeFrame_triangle (hL a) (T := T' a) (c := c) (t := t) (by
    rcases hc t ht with ⟨e, e'⟩ | ⟨e, ht', e'⟩ | ⟨e, ht', e'⟩ <;> subst e'
    exacts [Or.inl ⟨e, (hT a).symm⟩, Or.inr (Or.inl ⟨e, ht', (hT a).symm⟩),
      Or.inr (Or.inr ⟨e, ht', (hT a).symm⟩)]) (hf' a) (hb a)
  have happ a t (ht : t ∈ I) w : edgeFrame (pushRep (Φ a) r) (f' a) c (0, t) w =
      realChange (M a (r.map (c, t))) (lead r (K a) (c, t)) w :=
    hf.edge_apply (hr.2.1 _ (hp t ht)).2 (hm t ht) (hfr t ht) a
      (FarFloer.Signs.frameStructure_pushRep (hK a) r ▸ (hedge a t ht).2.2) w
  refine ⟨?_, fun a t ht => (hedge a t ht).1.contDiffWithinAt, fun a t ht =>
    FarFloer.Signs.frameStructure_pushRep (hK a) r ▸ (hedge a t ht).2.2, fun t ht =>
      ContinuousLinearMap.ext fun w => ?_⟩
  · refine continuousOn_clm_apply.2 fun w => ?_
    refine (ContinuousOn.realChange (M := fun q : ℝ × ℝ => M q.1 (r.map (c, q.2)))
      (S := fun q : ℝ × ℝ => lead r (K q.1) (c, q.2)) ?_ ?_ w).congr fun q hq => happ _ _ hq.2 w
    · exact hf.continuousOn.comp (f := fun q : ℝ × ℝ => (q.1, r.map (c, q.2)))
        (continuousOn_fst.prodMk ((continuousOn_map_of_contMDiffOn hr.2.2.1).comp
          (f := fun q : ℝ × ℝ => (c, q.2)) (by fun_prop) fun q hq => hp _ hq.2))
        fun q hq => ⟨mem_univ _, hm _ hq.2⟩
    · exact (continuousOn_lead_triangle hr hKc).comp (f := fun q : ℝ × ℝ => (q.1, (c, q.2)))
        (by fun_prop) fun q hq => ⟨mem_univ _, hp _ hq.2⟩
  · rw [happ t₀ t ht, hK₀, lead_complexPath_eq (hr.2.1 _ (hp t ht)).2 (hI t ht),
      hf.eq_one _ (hm t ht)]
    exact realChange_one w

variable [∀ a, IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Y a)]

/-- **Fields that change a framed representative** of a triangle to framed ones for the frames of
the images of the three subsets. -/
theorem AreMovingTriples.exists_fields (hM : AreMovingTriples Φ F F' A B C t₀)
    (hrF : IsFramedTriangle F r x y v k R) :
    ∃ (R' : ℝ) (N : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), R ≤ R' ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => N q.1 q.2) (univ ×ˢ triangleStrip) ∧
      (∀ a, ContDiffOn ℝ ∞ (N a) triangleStrip) ∧ (∀ p ∈ triangleStrip, N t₀ p = 1) ∧
      (∀ a S, IsFramedTriangle (F' a) (pushRep (Φ a) (withFrame r (N a) S)) (Φ a x) (Φ a y) (Φ a v)
        k R') ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', N a (s, t) = N a (s, -R') ∧
        N a (s, -t) = N a (s, R') ∧ N a (cornerPoint (s, t)) = N a (cornerPoint (s, -R'))) ∧
      ∀ᶠ a in 𝓝 t₀, ∀ p ∈ triangleStrip, IsUnit (N a p) := by
  have hR : 0 < R := zero_lt_one.trans_le hrF.one_le
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  choose L hL using fun a =>
    exists_isOverTriangle_pushRep (Φ a) (hM.ab.image_α a) (hM.ab.image_β a) (hM.ac.image_β a) hr
  have hI' a := mem_inter_of_isOverTriangle (hL a)
  have hκ a : frameStructure (pushRep (Φ a) r) = lead r (K a) :=
    FarFloer.Signs.frameStructure_pushRep (hK a) r
  have m1 (t : ℝ) : ((1 : ℝ), t) ∈ triangleStrip := ⟨⟨by simp, mem_univ _⟩, by simp⟩
  have m0 {t : ℝ} (ht : t ≠ 0) : ((0 : ℝ), t) ∈ triangleStrip := (edge_mem_triangleStrip ht).1
  -- the three edges
  have hα := isMovingField_edge hK hK₀ hKc hr hM.ab.frameα hM.ab.image_α
    (fun a => (hM.ab.extendsLocally' a).1) (fun a => (F' a).ab.bijective_α) (c := 1) (I := univ)
    (fun t _ => Or.inl ⟨rfl, rfl⟩) (fun t _ => hrF.map_smul_I _ (m1 t)) fun t _ => hrF.edge_one t
  have hβ := isMovingField_edge hK hK₀ hKc hr hM.ab.frameβ hM.ab.image_β
    (fun a => (hM.ab.extendsLocally' a).2) (fun a => (F' a).ab.bijective_β) (c := 0) (I := Iio 0)
    (fun t ht => Or.inr (Or.inl ⟨rfl, ht, rfl⟩)) (fun t ht => hrF.map_smul_I _ (m0 (ne_of_lt ht)))
    hrF.edge_lower
  have hγ := isMovingField_edge hK hK₀ hKc hr hM.ac.frameβ hM.ac.image_β
    (fun a => (hM.ac.extendsLocally' a).2) (fun a => (F' a).ac.bijective_β) (c := 0) (I := Ioi 0)
    (fun t ht => Or.inr (Or.inr ⟨rfl, ht, rfl⟩)) (fun t ht => hrF.map_smul_I _ (m0 (ne_of_gt ht)))
    hrF.edge_upper
  have hαc a t : edgeFrame (pushRep (Φ a) r) (F' a).ac.frameα 1 (0, t) =
      edgeFrame (pushRep (Φ a) r) (F' a).ab.frameα 1 (0, t) := by
    rw [edgeFrame, edgeFrame, (F' a).frame_α _
      (map_mem_of_isEdgePoint (hL a) (m1 t) (Or.inl ⟨rfl, rfl⟩))]
  have hinv a p (hp : p ∈ triangleStrip) := (hL a).2.1 p hp
  have hst {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≠ 0) : (s, t) ∈ triangleStrip :=
    ⟨⟨hs, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  have hcp {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t < 0) : cornerPoint (s, t) ∈ triangleStrip :=
    (cornerPoint_mem (q := (s, t)) ⟨hs, mem_univ _⟩ ht).1
  -- the left corner
  obtain ⟨m, hm, hmE⟩ := isMovingField_end (Φ := Φ) (J := Iic (-R)) (t₁ := -R) self_mem_Iic
    hrF.left
    (fun a s hs t ht => hinv a _ (hst hs (ne_of_lt (lt_of_le_of_lt ht (neg_lt_zero.2 hR)))))
    (f := fun a => (F' a).ab.frameβ) (g := fun a => (F' a).ab.frameα)
    (hM.ab.continuous_angle x hxI) (hM.ab.angle_eq x hxI)
    (fun a w => (F' a).ab.rotation _ (hI' a).1 w)
    (hβ.continuousOn.comp_continuous (f := fun a : ℝ => (a, -R)) (by fun_prop) fun a =>
      ⟨mem_univ _, neg_lt_zero.2 hR⟩) (hβ.eq_one _ (neg_lt_zero.2 hR))
  -- the right corner
  obtain ⟨n, hn, hnE⟩ := isMovingField_end (Φ := Φ) (J := Ici R) (t₁ := R) self_mem_Ici
    hrF.right (fun a s hs t ht => hinv a _ (hst hs (ne_of_gt (lt_of_lt_of_le hR ht))))
    (f := fun a => (F' a).ac.frameβ) (g := fun a => (F' a).ac.frameα)
    (θ' := fun a => shiftEnd k ((F' a).ac.angle (Φ a v)))
    ((continuous_shiftEnd k).comp (hM.ac.continuous_angle v hvI))
    (congrArg (shiftEnd k) (hM.ac.angle_eq v hvI))
    (fun a w => by rw [endRotation_shiftEnd_one]; exact (F' a).ac.rotation _ (hI' a).2.2 w)
    (hγ.continuousOn.comp_continuous (f := fun a : ℝ => (a, R)) (by fun_prop) fun a =>
      ⟨mem_univ _, hR⟩) (hγ.eq_one _ hR)
  -- the middle corner
  have hcor a {t : ℝ} (ht : t < 0) :
      edgeFrame (pushRep (Φ a) (reparam r cornerPoint)) (F' a).bc.frameβ 0 (0, t) =
        edgeFrame (pushRep (Φ a) r) (F' a).ac.frameβ 0 (0, (cornerPoint (0, t)).2) ∧
      edgeFrame (pushRep (Φ a) (reparam r cornerPoint)) (F' a).bc.frameα 1 (0, t) =
        edgeFrame (pushRep (Φ a) r) (F' a).ab.frameβ 0 (0, (cornerPoint (1, t)).2) := by
    obtain ⟨⟨e0, p0⟩, e1, p1⟩ := cornerPoint_edge ht
    constructor
    · show ((pushRep (Φ a) r).coframe (cornerPoint (0, t))).comp
        (((F' a).bc.frameβ ((pushRep (Φ a) r).map (cornerPoint (0, t)))).restrictScalars ℝ) = _
      rw [show cornerPoint (0, t) = (0, (cornerPoint (0, t)).2) from Prod.ext e0 rfl,
        (F' a).frame_γ _ (map_mem_of_isEdgePoint (hL a) (m0 p0.ne')
          (Or.inr (Or.inr ⟨rfl, p0, rfl⟩)))]
      rfl
    · show ((pushRep (Φ a) r).coframe (cornerPoint (1, t))).comp
        (((F' a).bc.frameα ((pushRep (Φ a) r).map (cornerPoint (1, t)))).restrictScalars ℝ) = _
      rw [show cornerPoint (1, t) = (0, (cornerPoint (1, t)).2) from Prod.ext e1 rfl,
        (F' a).frame_β _ (map_mem_of_isEdgePoint (hL a) (m0 p1.ne)
          (Or.inr (Or.inl ⟨rfl, p1, rfl⟩)))]
      rfl
  have hp0 := (cornerPoint_edge (neg_lt_zero.2 hR)).1.2
  obtain ⟨c, hc, hcE⟩ := isMovingField_end (Φ := Φ) (r := reparam r cornerPoint) (J := Iic (-R))
    (t₁ := -R) self_mem_Iic hrF.corner
    (fun a s hs t ht => hinv a _ (hcp hs (lt_of_le_of_lt ht (neg_lt_zero.2 hR))))
    (f := fun a => (F' a).bc.frameβ) (g := fun a => (F' a).bc.frameα)
    (hM.bc.continuous_angle y hyI) (hM.bc.angle_eq y hyI)
    (fun a w => (F' a).bc.rotation _ (hI' a).2.1 w)
    (by
      simp only [(hcor _ (neg_lt_zero.2 hR)).1]
      exact hγ.continuousOn.comp_continuous (f := fun a : ℝ => (a, (cornerPoint (0, -R)).2))
        (by fun_prop) fun a => ⟨mem_univ _, hp0⟩)
    ((hcor t₀ (neg_lt_zero.2 hR)).1.trans (hγ.eq_one _ hp0))
  simp only [hκ] at hm hn hmE hnE
  have hκc a p : frameStructure (pushRep (Φ a) (reparam r cornerPoint)) p =
      lead r (K a) (cornerPoint p) := congrFun (hκ a) (cornerPoint p)
  simp only [hκc] at hc hcE
  have hfit a t (ht : t ≤ -R) :
      ((if t < 0 then edgeFrame (pushRep (Φ a) r) (F' a).ab.frameβ 0 (0, t)
        else edgeFrame (pushRep (Φ a) r) (F' a).ac.frameβ 0 (0, t)) = m a 0 ∧
        edgeFrame (pushRep (Φ a) r) (F' a).ab.frameα 1 (0, t) = m a 1) ∧
      ((if -t < 0 then edgeFrame (pushRep (Φ a) r) (F' a).ab.frameβ 0 (0, -t)
        else edgeFrame (pushRep (Φ a) r) (F' a).ac.frameβ 0 (0, -t)) = n a 0 ∧
        edgeFrame (pushRep (Φ a) r) (F' a).ab.frameα 1 (0, -t) = n a 1) ∧
      (if (cornerPoint (0, t)).2 < 0 then
          edgeFrame (pushRep (Φ a) r) (F' a).ab.frameβ 0 (0, (cornerPoint (0, t)).2)
        else edgeFrame (pushRep (Φ a) r) (F' a).ac.frameβ 0 (0, (cornerPoint (0, t)).2)) = c a 0 ∧
      (if (cornerPoint (1, t)).2 < 0 then
          edgeFrame (pushRep (Φ a) r) (F' a).ab.frameβ 0 (0, (cornerPoint (1, t)).2)
        else edgeFrame (pushRep (Φ a) r) (F' a).ac.frameβ 0 (0, (cornerPoint (1, t)).2)) =
          c a 1 := by
    have ht0 : t < 0 := lt_of_le_of_lt ht (neg_lt_zero.2 hR)
    obtain ⟨⟨-, p0⟩, -, p1⟩ := cornerPoint_edge ht0
    rw [if_pos ht0, if_neg (by linarith), if_neg p0.le.not_gt, if_pos p1, ← hαc a (-t),
      ← (hcor a ht0).1, ← (hcor a ht0).2]
    have h2 := hnE a (-t) (le_neg.1 ht)
    exact ⟨⟨(hmE a t ht).1, (hmE a t ht).2.1⟩, ⟨h2.1, h2.2.1⟩, (hcE a t ht).1, (hcE a t ht).2.1⟩
  obtain ⟨R', G, hRR', hGc, hGs, hG, hG₀, hGe, hGR, hGu⟩ := exists_triangleStructureFill
    (a₀ := t₀) (κ := fun a => lead r (K a)) hrF.one_le (continuousOn_lead_triangle hr hKc)
    (fun a => hκ a ▸ contDiffOn_triangleStructure (hL a))
    (fun a p hp => hκ a ▸ triangleStructure_mul_self (hL a) hp)
    (fun p hp => hK₀ ▸ lead_complexPath_eq (hr.2.1 p hp).2 (hrF.map_smul_I p hp))
    (fun a s hs t ht => ⟨((hmE a t ht).2.2 s hs).1, ((hnE a (-t) (le_neg.1 ht)).2.2 s hs).1,
      ((hcE a t ht).2.2 s hs).1⟩) (hβ.ite hγ) hα hm hn hc hfit
  have hRt {t : ℝ} (ht : t ≤ -R') : t ≤ -R := ht.trans (neg_le_neg hRR')
  have hunit {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (w : Fin d → ℂ) :
      (pushRep (Φ a) r).frame p ((pushRep (Φ a) r).coframe p w) = w :=
    DFunLike.congr_fun (hinv a p hp).1 _
  refine ⟨R', G, hRR', hGc, hGs, hG₀, fun a S => ⟨hrF.one_le.trans hRR', fun p hp w => ?_,
    fun t w => ?_, fun t ht w => ?_, fun t ht w => ?_, fun s hs t ht => ⟨?_, ?_⟩,
    fun s hs t ht => ⟨?_, ?_⟩, fun s hs t ht => ⟨?_, ?_⟩⟩, fun a s hs t ht => ⟨?_, ?_, ?_⟩, hGu⟩
  · show (pushRep (Φ a) r).frame p (G a p (Complex.I • w)) =
      Complex.I • (pushRep (Φ a) r).frame p (G a p w)
    rw [← frame_triangleStructure (hL a) hp, hκ]
    exact congrArg _ (DFunLike.congr_fun (hG a p hp) w).symm
  · show (pushRep (Φ a) r).frame (1, t) (G a (1, t) w) = _
    rw [(hGe a t).1]
    exact hunit (m1 t) _
  · show (pushRep (Φ a) r).frame (0, t) (G a (0, t) w) = _
    rw [(hGe a t).2 ht.ne, if_pos ht]
    exact hunit (m0 ht.ne) _
  · show (pushRep (Φ a) r).frame (0, t) (G a (0, t) w) = _
    rw [(hGe a t).2 ht.ne', if_neg ht.le.not_gt]
    exact hunit (m0 ht.ne') _
  · exact congrArg (Φ a) (hrF.left s hs t (hRt ht)).1
  · show (pushRep (Φ a) r).frame (s, t) * G a (s, t) = _
    rw [(hGR a s hs t ht).1]
    exact ((hmE a t (hRt ht)).2.2 s hs).2
  · exact congrArg (Φ a) (hrF.corner s hs t (hRt ht)).1
  · show (pushRep (Φ a) r).frame (cornerPoint (s, t)) * G a (cornerPoint (s, t)) = _
    rw [(hGR a s hs t ht).2.2]
    exact ((hcE a t (hRt ht)).2.2 s hs).2
  · exact congrArg (Φ a) (hrF.right s hs t (hRR'.trans ht)).1
  · show (pushRep (Φ a) r).frame (s, t) * G a (s, t) = _
    have e := (hGR a s hs (-t) (neg_le_neg ht)).2.1
    rw [neg_neg] at e
    rw [e]
    exact ((hnE a t (hRR'.trans ht)).2.2 s hs).2
  · exact (hGR a s hs t ht).1.trans (hGR a s hs _ le_rfl).1.symm
  · have e := (hGR a s hs _ le_rfl).2.1
    rw [neg_neg] at e
    exact (hGR a s hs t ht).2.1.trans e.symm
  · exact (hGR a s hs t ht).2.2.trans (hGR a s hs _ le_rfl).2.2.symm

end Edges

end RefinedNotions
