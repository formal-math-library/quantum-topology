/-
The ribbon graph given by the vectors in the bands of a ribbon diagram over a surface.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Banded
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Places
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap

/-!
# The ribbon graph given by the vectors in the bands

A `RibbonGraphB.SurfaceDiagram` with changes of parameters of its coupons and vectors in its bands,
as in `Links5.SurfaceSkein.IsBanded`, gives a `Canon.EmbeddedRibbonGraph`: its annuli are the
circles, its other ribbons the arcs, both run in their directions.

## Main definitions and results

* `Links5.SurfaceSkein.IsBanded.eq_of_strand_eq`: distinct parameters give distinct points.
* `Links5.SurfaceSkein.IsBanded.graph`: the ribbon graph.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject)
open RibbonGraphB (SurfaceDiagram IsOrientedAtlas dirParam level outward shear spaceDeriv
  unitSquare)

/-- Vectors are independent when they are so as triples. -/
theorem linearIndependent_of_triple {a b : (ℝ × ℝ) × ℝ}
    (h : LinearIndependent ℝ ![triple a, triple b]) : LinearIndependent ℝ ![a, b] :=
  LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1 h x y <| by
    rw [← map_smul, ← map_smul, ← map_add, hxy, map_zero]

/-- A periodic map is periodic in the parameter that runs in a direction. -/
theorem periodic_dirParam {β : Type*} {f : ℝ → β} (hf : Periodic f 1) (d : Bool) :
    Periodic (fun t => f (dirParam d t)) 1 := fun t => by
  cases d
  · simp only [dirParam, Bool.false_eq_true, if_false]
    rw [show (1 : ℝ) - (t + 1) = 1 - t - 1 by ring, hf.sub_eq]
  · simp only [dirParam, if_true, hf t]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}
  {S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)}
  {g : Fin S.graph.coupons → ℝ × ℝ → ℝ} {w : Fin S.graph.ribbons → ℝ → (ℝ × ℝ) × ℝ}

variable (S w) in
/-- A ribbon with the vectors in its band, run in its direction. -/
def directedBand (r : Fin S.graph.ribbons) (t : ℝ) :
    TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) :=
  ⟨S.strand r (dirParam (S.graph.dir r) t), w r (dirParam (S.graph.dir r) t)⟩

variable (S w) in
/-- The velocity of a ribbon run in its direction. -/
theorem triple_velocity_directedBand (r : Fin S.graph.ribbons) {J : Set ℝ} {t : ℝ}
    (hJ : UniqueMDiffWithinAt 𝓘(ℝ) J t) :
    triple (mfderivWithin 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fun u => (directedBand S w r u).proj) J t
      (1 : ℝ)) =
      outward (S.graph.dir r) • spaceDeriv (S.strand r) (dirParam (S.graph.dir r) t) 1 := by
  have hS : ∀ s, MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (S.strand r) s :=
    (S.contMDiff_strand r).mdifferentiable (by simp)
  have hd := (RibbonGraphB.hasDerivAt_dirParam (S.graph.dir r) t).hasFDerivAt
  have hf : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun u => S.strand r (dirParam (S.graph.dir r) u)) t :=
    (hS _).comp t hd.differentiableAt.mdifferentiableAt
  rw [← RibbonGraphB.spaceDeriv_smul]
  refine Eq.trans ?_ ((RibbonGraphB.spaceDeriv_comp (hS _) hd 1).trans ?_)
  · rw [RibbonGraphB.spaceDeriv_eq_mfderiv hf, ← mfderivWithin_eq_mfderiv hJ hf]
    rfl
  · simp

/-- The velocity of an annulus is periodic. -/
theorem periodic_spaceDeriv_strand {r : Fin S.graph.ribbons} (hr : S.graph.annular r = true) :
    Periodic (fun s => spaceDeriv (S.strand r) s 1) 1 := fun s => by
  have hd : HasFDerivAt (fun u : ℝ => u + 1) (ContinuousLinearMap.id ℝ ℝ) s :=
    (hasFDerivAt_id s).add_const 1
  refine (RibbonGraphB.spaceDeriv_comp (P := S.strand r)
    ((S.contMDiff_strand r).mdifferentiable (by simp) _) hd 1).symm.trans ?_
  rw [show (fun u => S.strand r (u + 1)) = S.strand r from funext (S.annular_periodic r hr).1]

namespace IsBanded

/-- A point of an annulus, with all that it carries, has a parameter in the interval. -/
theorem exists_parameter (h : IsBanded S g w) {r : Fin S.graph.ribbons} {s : ℝ}
    (hs : S.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℤ, (S.graph.annular r = true ∨ k = 0) ∧ s + k ∈ Icc (0 : ℝ) 1 ∧
      S.strand r (s + k) = S.strand r s ∧ w r (s + k) = w r s ∧
        spaceDeriv (S.strand r) (s + k) 1 = spaceDeriv (S.strand r) s 1 := by
  by_cases hI : s ∈ Icc (0 : ℝ) 1
  · exact ⟨0, .inr rfl, by simpa using hI, by simp, by simp, by simp⟩
  · have hr := hs.resolve_right hI
    refine ⟨-⌊s⌋, .inl hr, ?_, by simpa using (S.annular_periodic r hr).1.int_mul (-⌊s⌋) s,
      by simpa using (h.periodic r hr).int_mul (-⌊s⌋) s,
      by simpa using (periodic_spaceDeriv_strand hr).int_mul (-⌊s⌋) s⟩
    push_cast
    exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩

/-- Distinct parameters give distinct points, up to full turns along the annuli. -/
theorem eq_of_strand_eq (h : IsBanded S g w) {r r' : Fin S.graph.ribbons} {s s' : ℝ}
    (hs : S.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1)
    (hs' : S.graph.annular r' = true ∨ s' ∈ Icc (0 : ℝ) 1) (e : S.strand r s = S.strand r' s') :
    r = r' ∧ ∃ k : ℤ, s' = s + k ∧ (S.graph.annular r = true ∨ k = 0) := by
  obtain ⟨k, hk, hI, hS, -, -⟩ := h.exists_parameter hs
  obtain ⟨k', hk', hI', hS', -, -⟩ := h.exists_parameter hs'
  obtain ⟨rfl, h1⟩ := S.strand_injective r r' _ _ hI hI' (hS.trans (e.trans hS'.symm))
  refine ⟨rfl, ?_⟩
  rcases h1 with h1 | ⟨hr, h1⟩
  · refine ⟨k - k', by push_cast; linarith, ?_⟩
    rcases hk with hk | rfl
    · exact .inl hk
    · exact hk'.imp_right fun h => by rw [h, sub_zero]
  · rcases (abs_eq zero_le_one).1 h1 with h1 | h1
    · exact ⟨k - k' - 1, by push_cast; linarith, .inl hr⟩
    · exact ⟨k - k' + 1, by push_cast; linarith, .inl hr⟩

/-- The direction of a ribbon and the vector in its band are independent. -/
theorem linearIndependent (h : IsBanded S g w) {r : Fin S.graph.ribbons} {J : Set ℝ} {t : ℝ}
    (ht : S.graph.annular r = true ∨ t ∈ Icc (0 : ℝ) 1) (hJ : UniqueMDiffWithinAt 𝓘(ℝ) J t) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun u => (directedBand S w r u).proj) J t (1 : ℝ) : (ℝ × ℝ) × ℝ),
        (directedBand S w r t).2] := by
  refine linearIndependent_of_triple ?_
  rw [triple_velocity_directedBand S w r hJ]
  obtain ⟨k, -, hI, -, hw, hv⟩ := h.exists_parameter (r := r) (s := dirParam (S.graph.dir r) t)
    (ht.imp_right RibbonGraphB.dirParam_mem_Icc)
  have := RibbonGraphB.linearIndependent_of_det3_pos (h.det3_pos r _ hI)
  rwa [hw, hv] at this

/-- The differential of a coupon with new parameters. -/
theorem spaceDeriv_coupon (h : IsBanded S g w) (c : Fin S.graph.coupons) (p v : ℝ × ℝ) :
    spaceDeriv (fun q => S.plaque c (shear (g c) q)) p v =
      spaceDeriv (S.plaque c) (shear (g c) p) (fderiv ℝ (shear (g c)) p v) :=
  RibbonGraphB.spaceDeriv_comp ((S.contMDiff_plaque c).mdifferentiable (by simp) _)
    ((RibbonGraphB.contDiff_shear (h.shift c).contDiff).differentiable (by simp) p).hasFDerivAt v

/-- The new parameters of a coupon stay in the square. -/
theorem bijOn_shear (h : IsBanded S g w) (c : Fin S.graph.coupons) :
    BijOn (shear (g c)) unitSquare unitSquare :=
  RibbonGraphB.bijOn_shear (h.shift c).contDiff (h.shift c).side (h.shift c).pos

/-- A coupon with new parameters is smooth. -/
theorem contMDiff_coupon (h : IsBanded S g w) (c : Fin S.graph.coupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ fun q => S.plaque c (shear (g c) q) :=
  (S.contMDiff_plaque c).comp (RibbonGraphB.contDiff_shear (h.shift c).contDiff).contMDiff

/-- The differential of a coupon with new parameters, as a triple. -/
theorem triple_differential_coupon (h : IsBanded S g w) (c : Fin S.graph.coupons) (p v : ℝ × ℝ) :
    triple (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun q => S.plaque c (shear (g c) q)) p v) =
        spaceDeriv (fun q => S.plaque c (shear (g c) q)) p v :=
  (RibbonGraphB.spaceDeriv_eq_mfderiv ((h.contMDiff_coupon c).mdifferentiable (by simp) p) v).symm

/-- A point of a ribbon on a coupon is an end attached to it. -/
theorem exists_leg_of_mem_coupon (h : IsBanded S g w) {r : Fin S.graph.ribbons} {s : ℝ}
    (hs : S.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1) {c : Fin S.graph.coupons}
    (hc : S.strand r s ∈ (fun q => S.plaque c (shear (g c) q)) '' Icc (0 : ℝ × ℝ) 1) :
    ∃ e top, (r, e) ∈ S.graph.legs c top ∧ s = level e := by
  obtain ⟨k, hk, hI, hS, -, -⟩ := h.exists_parameter hs
  obtain ⟨q, hq, hqs⟩ := hc
  rw [Icc_prod_eq] at hq
  obtain ⟨e, top, hl, he, -⟩ := S.strand_plaque r c _ _ hI ((h.bijOn_shear c).mapsTo hq)
    (hS.trans hqs.symm)
  have hr : S.graph.annular r ≠ true := fun hr => S.graph.annular_not_leg _ _ _ _ hr hl
  rw [hk.resolve_left hr] at he
  exact ⟨e, top, hl, by simpa using he⟩

/-- A ribbon with the vectors in its band is smooth. -/
theorem contMDiff_directedBand (h : IsBanded S g w) (r : Fin S.graph.ribbons) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ (directedBand S w r) :=
  (h.smooth r).comp (RibbonGraphB.contDiff_dirParam (S.graph.dir r)).contMDiff

/-- The ribbon graph given by the vectors in the bands. -/
def graph (h : IsBanded S g w) : Canon.EmbeddedRibbonGraph C (Canon.CouponColour C)
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) where
  numLoops := Fintype.card {r : Fin S.graph.ribbons // S.graph.annular r = true}
  numEdges := Fintype.card {r : Fin S.graph.ribbons // S.graph.annular r = false}
  numCoupons := S.graph.coupons
  numEnds := Nat.card {b // S.graph.IsFree b}
  loop i := directedBand S w (loopIndex S.graph i).1
  edge i := directedBand S w (edgeIndex S.graph i).1
  coupon c q := S.plaque c (shear (g c) q)
  loopColour i := S.colouring.ribbon (loopIndex S.graph i).1
  edgeColour i := S.colouring.ribbon (edgeIndex S.graph i).1
  label := couponLabel S.colouring
  endpoint := endpointEquiv S.colouring
  isFramedLinkBand :=
    { smooth := fun i => h.contMDiff_directedBand _
      periodic := fun i t => Bundle.TotalSpace.ext
        (periodic_dirParam (S.annular_periodic _ (loopIndex S.graph i).2).1 _ t)
        (heq_of_eq (periodic_dirParam (h.periodic _ (loopIndex S.graph i).2) _ t))
      injective := fun i j s t e => by
        obtain ⟨hr, k, hk, -⟩ := h.eq_of_strand_eq (.inl (loopIndex S.graph i).2)
          (.inl (loopIndex S.graph j).2) e
        obtain rfl : i = j := (loopIndex S.graph).injective (Subtype.ext hr)
        refine ⟨rfl, ?_⟩
        cases hd : S.graph.dir (loopIndex S.graph i).1 <;> rw [hd] at hk
        · simp only [dirParam, Bool.false_eq_true, if_false] at hk
          exact ⟨-k, by push_cast; linarith⟩
        · simp only [dirParam, if_true] at hk
          exact ⟨k, hk⟩
      independent := fun i t => by
        have := h.linearIndependent (.inl (loopIndex S.graph i).2)
          (uniqueMDiffWithinAt_univ 𝓘(ℝ) (x := t))
        rwa [mfderivWithin_univ] at this }
  smooth_edge i := (h.contMDiff_directedBand _).contMDiffOn
  independent_edge i t ht :=
    h.linearIndependent (.inr ht) (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt
  smooth_coupon c := h.contMDiff_coupon c
  immersed_coupon c p hp := by
    rw [Icc_prod_eq] at hp
    refine .of_comp (f := triple) ?_
    have e : triple ∘ Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
        (fun q => S.plaque c (shear (g c) q)) p =
          spaceDeriv (S.plaque c) (shear (g c) p) ∘ fderiv ℝ (shear (g c)) p := funext fun v =>
      (h.triple_differential_coupon c p v).trans (h.spaceDeriv_coupon c p v)
    rw [e]
    exact (S.plaque_immersion c _ ((h.bijOn_shear c).mapsTo hp)).comp
      (RibbonGraphB.injective_fderiv_shear (h.shift c).contDiff ((h.shift c).pos p hp))
  injOn_edge p hp q hq e := by
    obtain ⟨hr, k, hk, hk'⟩ := h.eq_of_strand_eq (.inr (RibbonGraphB.dirParam_mem_Icc hp))
      (.inr (RibbonGraphB.dirParam_mem_Icc hq)) e
    have hpq : p.1 = q.1 := (edgeIndex S.graph).injective (Subtype.ext hr)
    refine Prod.ext hpq ?_
    rw [hk'.resolve_left (by simp [(edgeIndex S.graph p.1).2]), Int.cast_zero, add_zero,
      ← hpq] at hk
    exact (RibbonGraphB.dirParam_injective _ hk).symm
  injOn_coupon p hp q hq e := by
    have hp' : p.2 ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
    have hq' : q.2 ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    obtain ⟨h1, h2⟩ := S.plaque_injective _ _ _ _ ((h.bijOn_shear p.1).mapsTo hp')
      ((h.bijOn_shear q.1).mapsTo hq') e
    refine Prod.ext h1 ((h.bijOn_shear p.1).injOn hp' hq' ?_)
    rw [h2, h1]
  loop_ne_edge i j s t ht e := by
    obtain ⟨hr, -⟩ := h.eq_of_strand_eq (.inl (loopIndex S.graph i).2)
      (.inr (RibbonGraphB.dirParam_mem_Icc ht)) e
    exact Bool.noConfusion ((loopIndex S.graph i).2.symm.trans (hr ▸ (edgeIndex S.graph j).2))
  loop_notMem_coupon i s c hc := by
    obtain ⟨e, top, hl, -⟩ := h.exists_leg_of_mem_coupon (.inl (loopIndex S.graph i).2) hc
    exact S.graph.annular_not_leg _ _ _ _ (loopIndex S.graph i).2 hl
  edge_notMem_coupon i t ht c hc := by
    obtain ⟨e, top, -, hs⟩ := h.exists_leg_of_mem_coupon
      (.inr (RibbonGraphB.dirParam_mem_Icc (Ioo_subset_Icc_self ht))) hc
    have := RibbonGraphB.dirParam_mem_Ioo (d := S.graph.dir (edgeIndex S.graph i).1) ht
    rw [hs] at this
    cases e <;> simp [level] at this
  end_notMem_coupon i b e he c hc := by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    obtain ⟨e', top, hl, hs⟩ := h.exists_leg_of_mem_coupon
      (.inr (RibbonGraphB.dirParam_mem_Icc hb)) hc
    rw [RibbonGraphB.dirParam_end] at hs
    rw [← RibbonGraphB.level_injective hs] at hl
    exact (isFree_of_endpointEquiv he).2 _ _ hl
  attached i b c p hp := by
    have hl := legEnd_placeEquiv hp
    have hd := RibbonGraphB.dirParam_end (S.graph.dir (edgeIndex S.graph i).1) b
    have hpt := portPoint_eq p
    have hend := portEnd_eq p
    have harr := arrives_eq p
    have hc := coupon_placeEquiv p
    set ℓ := placeEquiv S.colouring ⟨c, p⟩ with hℓ
    clear_value ℓ
    subst hc
    have hmem : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hend, hl]
    · rw [harr, hl]
      fin_cases b <;> cases S.graph.dir (edgeIndex S.graph i).1 <;> simp [finTwoEquiv]
    · rw [hpt, ← h.leg_base ℓ, hl, ← hd]
      rfl
    · obtain ⟨a, ha, hv⟩ := h.leg_velocity ℓ
      obtain ⟨a', ha', hw⟩ := h.leg_band ℓ
      rw [hl, ← hd] at hv hw
      refine ⟨RibbonGraphB.legSign S.graph ℓ * a, -(RibbonGraphB.legSign S.graph ℓ * a'), ?_, ?_,
        ?_, ?_⟩
      · rw [hend, RibbonGraphB.legSign]
        cases S.graph.upward (S.graph.legEnd ℓ) !ℓ.top <;> simp [outward, ha]
      · nlinarith [mul_pos ha ha', RibbonGraphB.legSign_mul_self S.graph ℓ]
      · refine triple.injective ?_
        rw [map_smul, h.triple_differential_coupon, hpt]
        exact (triple_velocity_directedBand S w _
          (uniqueDiffOn_Icc zero_lt_one _ hmem).uniqueMDiffWithinAt).trans hv
      · refine triple.injective ?_
        rw [map_smul, h.triple_differential_coupon, hpt]
        exact hw

end IsBanded

end Links5.SurfaceSkein

end
