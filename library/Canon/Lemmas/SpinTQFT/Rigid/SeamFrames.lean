/-
Path transports on the frames over a closed surface in a manifold.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Manifold.SpinTorsor

/-!
# Path transports on the frames over a seam

Let a closed set of a manifold be the injective image of a manifold `N`, and let a map carry the
frames of `N` to frames over the set.  Two path transports on the frames over the set that agree
on turns of planes and on the carried paths differ by a gauge transformation that is trivial on
the carried frames: paths lift from `N`, and a loop of frames over one point is a combination of
turns.

## Main results

* `PathTransport.eq_of_forall_proj_eq`: agreement on the loops over one point.
* `PathTransport.exists_gauge_of_seam`: the gauge transformation.
-/

open Set Function Topology Module
open scoped Manifold

noncomputable section

universe u v

namespace PathTransport

section Loops

variable {X : Type*} [TopologicalSpace X] {G : Type*} [CommGroup G]

/-- For commutative values the holonomy is a homomorphism on the fundamental group itself. -/
def commLoopHom (τ : PathTransport X G) (x : X) : FundamentalGroup X x →* G where
  toFun g := τ.loopHom x (MulOpposite.op g)
  map_one' := map_one (τ.loopHom x)
  map_mul' g g' := by rw [MulOpposite.op_mul, map_mul, mul_comm]

@[simp]
theorem commLoopHom_fromPath (τ : PathTransport X G) {x : X} (γ : Path x x) :
    τ.commLoopHom x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = τ.toFun γ :=
  rfl

end Loops

open Manifold OrientedFrameBundle

section Frames

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {S : Set M} {G : Type*} [CommGroup G]

/-- Two transports on the frames over a set that agree on the turns of planes agree on the loops
that stay over one point. -/
theorem eq_of_forall_proj_eq (τ τ' : PathTransport {p : OrientedFrameBundle o // proj p ∈ S} G)
    (hrot : ∀ (p : OrientedFrameBundle o) (hp : proj p ∈ S) (i j : Fin (finrank ℝ E)) (h : i ≠ j),
      τ.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j h)).subtypeMk fun _ => hp) =
        τ'.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j h)).subtypeMk fun _ => hp))
    {p : {p : OrientedFrameBundle o // proj p ∈ S}} (ℓ : Path p p)
    (hℓ : ∀ t, proj (ℓ t).1 = proj p.1) : τ.toFun ℓ = τ'.toFun ℓ := by
  obtain ⟨μ, hμ⟩ := exists_path_frameOfMatrix_eq p.1 (ℓ.map continuous_subtype_val) hℓ
  let Ψ : C(↥(Matrix.DetPos (Fin (finrank ℝ E))), {q : OrientedFrameBundle o // proj q ∈ S}) :=
    ⟨fun A => ⟨frameOfMatrix p.1 A, p.2⟩, (frameOfMatrix p.1).continuous.subtype_mk _⟩
  have key : (τ.commLoopHom (Ψ 1)).comp (FundamentalGroup.map Ψ 1) =
      (τ'.commLoopHom (Ψ 1)).comp (FundamentalGroup.map Ψ 1) := by
    refine MonoidHom.eq_of_eqOn_top ?_
    rw [← Matrix.DetPos.closure_rotationClass]
    refine MonoidHom.eqOn_closure ?_
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    show τ.toFun (((FundamentalGroup.circleLoop (Matrix.rotationLoop i j hij)).cast
        (Matrix.rotationLoop_one i j hij).symm (Matrix.rotationLoop_one i j hij).symm).map
          Ψ.continuous) = τ'.toFun _
    have h : ∀ t, (((FundamentalGroup.circleLoop (Matrix.rotationLoop i j hij)).cast
        (Matrix.rotationLoop_one i j hij).symm (Matrix.rotationLoop_one i j hij).symm).map
          Ψ.continuous) t =
        ((FundamentalGroup.circleLoop (rotationLoop p.1 i j hij)).subtypeMk fun _ => p.2) t :=
      fun t => Subtype.ext (frameOfMatrix_rotationLoop p.1 i j hij _)
    exact (τ.toFun_congr _ _ h).trans ((hrot p.1 p.2 i j hij).trans (τ'.toFun_congr _ _ h).symm)
  have hl : ∀ t, ℓ t = (μ.map Ψ.continuous) t := fun t => Subtype.ext (hμ t).symm
  rw [τ.toFun_congr _ _ hl, τ'.toFun_congr _ _ hl]
  exact DFunLike.congr_fun key (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {oN : Manifold.Orientation I' N}

/-- **Transports on the frames over a seam.**  If two transports agree on turns and on the paths
carried from the frames of `N`, the second is a gauge transform of the first by a function that is
one on the carried frames, when every point of `N` has a frame. -/
theorem exists_gauge_of_seam (τ τ' : PathTransport {p : OrientedFrameBundle o // proj p ∈ S} G)
    (hrot : ∀ (p : OrientedFrameBundle o) (hp : proj p ∈ S) (i j : Fin (finrank ℝ E)) (h : i ≠ j),
      τ.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j h)).subtypeMk fun _ => hp) =
        τ'.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j h)).subtypeMk fun _ => hp))
    (s : C(N, M)) (hs : ∀ y, s y ∈ S) (r : C(S, N)) (hsr : ∀ x, s (r x) = x)
    (hrs : ∀ y, r ⟨s y, hs y⟩ = y)
    (a : C(OrientedFrameBundle oN, {p : OrientedFrameBundle o // proj p ∈ S}))
    (ha : ∀ q, proj (a q).1 = s (proj q)) (hframe : ∀ y : N, ∃ q : OrientedFrameBundle oN, proj q = y)
    (hagree : τ.comap a = τ'.comap a) :
    ∃ u : {p : OrientedFrameBundle o // proj p ∈ S} → G,
      (∀ q, u (a q) = 1) ∧ τ' = τ.gauge u := by
  classical
  let π : C({p : OrientedFrameBundle o // proj p ∈ S}, N) :=
    r.comp ⟨fun p => ⟨proj p.1, p.2⟩, (proj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hsπ : ∀ p, s (π p) = proj p.1 := fun p => hsr _
  have hπa : ∀ q, π (a q) = proj q := fun q => by
    show r ⟨proj (a q).1, (a q).2⟩ = proj q
    rw [← hrs (proj q)]
    exact congrArg r (Subtype.ext (ha q))
  have htr : ∀ b : N, ∃ U : Set N, IsOpen U ∧ b ∈ U ∧
      ∃ T : {p : OrientedFrameBundle o // proj p ∈ S} → N → {p : OrientedFrameBundle o // proj p ∈ S},
      ContinuousOn (fun z : {p : OrientedFrameBundle o // proj p ∈ S} × N => T z.1 z.2)
        {z | π z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', π q ∈ U → b' ∈ U → π (T q b') = b') ∧ ∀ q, π q ∈ U → T q (π q) = q := by
    intro b
    obtain ⟨U, hUo, hbU, T, hTc, hT, hT'⟩ := exists_isOpen_transport o (s b)
    let T₀ : {p : OrientedFrameBundle o // proj p ∈ S} → N →
        {p : OrientedFrameBundle o // proj p ∈ S} := fun q y =>
      if h : proj (T q.1 (s y)) ∈ S then ⟨T q.1 (s y), h⟩ else q
    have hU : ∀ q, π q ∈ s ⁻¹' U → proj q.1 ∈ U := fun q hq => by rwa [← hsπ]
    have hTs : ∀ q y, π q ∈ s ⁻¹' U → y ∈ s ⁻¹' U → proj (T q.1 (s y)) = s y :=
      fun q y hq hy => hT _ _ (hU q hq) hy
    refine ⟨s ⁻¹' U, hUo.preimage s.continuous, hbU, T₀, ?_, fun q y hq hy => ?_, fun q hq => ?_⟩
    · have hc : ContinuousOn (fun z : {p : OrientedFrameBundle o // proj p ∈ S} × N =>
          T z.1.1 (s z.2)) {z | π z.1 ∈ s ⁻¹' U ∧ z.2 ∈ s ⁻¹' U} :=
        hTc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (s.continuous.comp continuous_snd)).continuousOn fun z hz => ⟨hU _ hz.1, hz.2⟩
      refine IsInducing.subtypeVal.continuousOn_iff.2 (hc.congr fun z hz => ?_)
      show (T₀ z.1 z.2).1 = _
      simp only [T₀]
      rw [dif_pos (by rw [hTs _ _ hz.1 hz.2]; exact hs _)]
    · have h : proj (T q.1 (s y)) ∈ S := by rw [hTs _ _ hq hy]; exact hs _
      simp only [T₀, dif_pos h]
      show r ⟨proj (T q.1 (s y)), h⟩ = y
      exact (congrArg r (Subtype.ext (hTs _ _ hq hy))).trans (hrs y)
    · have e : T q.1 (s (π q)) = q.1 := by rw [hsπ]; exact hT' _ (hU q hq)
      have h : proj (T q.1 (s (π q))) ∈ S := by rw [e]; exact q.2
      simp only [T₀, dif_pos h]
      exact Subtype.ext e
  -- transports agree on loops whose projection is null
  have hloop : ∀ {p : {p : OrientedFrameBundle o // proj p ∈ S}} (ℓ : Path p p),
      (ℓ.map π.continuous).Homotopic (Path.refl (π p)) → τ.toFun ℓ = τ'.toFun ℓ := by
    intro p ℓ hℓ
    obtain ⟨ℓ', hℓ', he⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one π htr p
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))
      (Path.Homotopic.Quotient.eq.2 hℓ)
    have hh : ℓ'.Homotopic ℓ := Path.Homotopic.Quotient.eq.1 he
    rw [← τ.map_homotopic hh, ← τ'.map_homotopic hh]
    exact eq_of_forall_proj_eq τ τ' hrot ℓ' fun t => by rw [← hsπ, hℓ', hsπ]
  -- transports agree on the paths between carried frames
  have hpath : ∀ {q q' : OrientedFrameBundle oN} (γ : Path (a q) (a q')),
      τ.toFun γ = τ'.toFun γ := by
    intro q q' γ
    let γN : C(unitInterval, N) := π.comp γ.toContinuousMap
    obtain ⟨α, hα0, hα⟩ := OrientedFrameBundle.exists_lift oN γN q (by
      show proj q = π (γ 0)
      rw [γ.source, hπa])
    have h1 : proj (α 1) = proj q' := by
      rw [hα 1]
      show π (γ 1) = _
      rw [γ.target, hπa]
    obtain ⟨β, hβ⟩ := exists_path_forall_proj_eq (α 1) q' h1
    let δ : Path q q' := Path.trans (⟨α, hα0, rfl⟩ : Path q (α 1)) β
    have hδ : τ.toFun (δ.map a.continuous) = τ'.toFun (δ.map a.continuous) :=
      congrArg (fun ρ : PathTransport (OrientedFrameBundle oN) G => ρ.toFun δ) hagree
    have hnull : ((γ.trans (δ.map a.continuous).symm).map π.continuous).Homotopic
        (Path.refl (π (a q))) := by
      have hsame : ((δ.map a.continuous).map π.continuous).Homotopic (γ.map π.continuous) := by
        have he : (δ.map a.continuous).map π.continuous =
            (γ.map π.continuous).trans (Path.refl (π (a q'))) := by
          refine Path.ext (funext fun t => ?_)
          show π (a (δ t)) = _
          rw [hπa]
          simp only [δ, Path.trans_apply]
          split_ifs with ht
          · exact hα _
          · rw [hβ, hα]
            show π (γ 1) = π (a q')
            rw [γ.target]
        rw [he]
        exact ⟨Path.Homotopy.transRefl _⟩
      rw [Path.map_trans, Path.map_symm]
      exact (Path.Homotopic.hcomp hsame.symm (Path.Homotopic.refl _)).trans
        (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩)
    have h := hloop _ hnull
    rw [τ.map_trans, τ'.map_trans, toFun_symm, toFun_symm, hδ] at h
    exact mul_right_cancel h
  -- every frame over the set is joined to a carried one
  have hjoin : ∀ p : {p : OrientedFrameBundle o // proj p ∈ S},
      ∃ (q : OrientedFrameBundle oN) (γ : Path (a q) p), True := by
    intro p
    obtain ⟨q, hq⟩ := hframe (π p)
    have h : proj (a q).1 = proj p.1 := by rw [ha, hq, hsπ]
    obtain ⟨γ, hγ⟩ := exists_path_forall_proj_eq (a q).1 p.1 h
    exact ⟨q, γ.subtypeMk fun t => (show proj (γ t) ∈ S by rw [hγ]; exact (a q).2), trivial⟩
  choose Q Γ _ using hjoin
  refine ⟨fun p => (τ.toFun (Γ p))⁻¹ * τ'.toFun (Γ p), fun q => ?_, ext' fun {p p'} γ => ?_⟩
  · show (τ.toFun (Γ (a q)))⁻¹ * τ'.toFun (Γ (a q)) = 1
    rw [hpath (Γ (a q)), inv_mul_cancel]
  · have h := hpath ((Γ p).trans (γ.trans (Γ p').symm))
    simp only [map_trans, toFun_symm] at h
    rw [gauge_toFun]
    calc τ'.toFun γ = (τ'.toFun (Γ p))⁻¹ *
          (τ'.toFun (Γ p) * (τ'.toFun γ * (τ'.toFun (Γ p'))⁻¹)) * τ'.toFun (Γ p') := by group
      _ = (τ'.toFun (Γ p))⁻¹ * (τ.toFun (Γ p) * (τ.toFun γ * (τ.toFun (Γ p'))⁻¹)) *
          τ'.toFun (Γ p') := by rw [h]
      _ = _ := by simp only [mul_inv_rev, inv_inv, mul_assoc]

end Frames

end PathTransport

end
