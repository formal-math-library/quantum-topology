/-
The exterior of a smoothing at a crossing glued to a band in the surgered manifold.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.BandTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Squeeze
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SumGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.TurnsLink
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BoxSphere
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.ImageTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling

/-!
# The gluing at a crossing

Let zero surgery on the crossing circle of a box carry the link of the box into a manifold.  The
smoothing at the box is isotopic to a link in the 3-sphere of which that manifold shows itself as
the sum at two balls, so the exterior of the image of the link is glued from that of the smoothing
and a connected band, matched with the pair of pants times the circle, for every tube of the image
radially thinner than a given one.

## Main results

* `SeibergWitten.TorsionSide.exists_crossingGluing`: that gluing, the band matched with the pair
  of pants times the circle.
-/

open Set Filter Function Knot Kirby.CrossingCircle
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide

open BallCut

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- A tube of the image of the components of a link other than the last two, thin enough, comes
from a tube of the link. -/
private theorem exists_pullbackTube {m : ℕ} {LS : Link (𝓡 3) S3 (m + 2)} {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {G : S3 → Y}
    (hinj : InjOn G (range (LS (Fin.last (m + 1))))ᶜ)
    (hloc : ∀ x ∉ range (LS (Fin.last (m + 1))), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ range (LS (Fin.last (m + 1))), o3.PreservesAt oY G x)
    (TS : Tube LS) (hTS : TS.PreservesOrientation o3) {Ln : Link (𝓡 3) Y m}
    (hLn : ∀ i t, Ln i t = G (LS i.castSucc.castSucc t)) (T₁ : Tube Ln)
    (hT₁ : T₁.PreservesOrientation oY)
    (hT₁n : ∀ i, range (T₁ i) ⊆ G '' range (TS i.castSucc.castSucc)) :
    ∃ T₀ : Tube LS, T₀.PreservesOrientation o3 ∧
      ∀ (j : Fin m) p, G (T₀ j.castSucc.castSucc p) = T₁ j p := by
  let slot : Fin 2 ↪ Fin (m + 2) := Fin.natAddEmb m
  have hlow : ∀ i : {i // i ∉ range slot}, i.1.val < m := fun i => by
    by_contra h
    refine i.2 ⟨⟨i.1.val - m, by omega⟩, Fin.ext ?_⟩
    show m + (i.1.val - m) = i.1.val
    omega
  let low : {i // i ∉ range slot} ↪ Fin m :=
    ⟨fun i => ⟨i.1, hlow i⟩, fun i j e => Subtype.ext (Fin.ext (congrArg Fin.val e :))⟩
  have hlow' : ∀ i, i.1 = (low i).castSucc.castSucc := fun _ => Fin.ext rfl
  have hoff : ∀ (j : Fin m) t, LS j.castSucc.castSucc t ∉ range (LS (Fin.last (m + 1))) :=
    fun j t ⟨s, hs⟩ => (Fin.castSucc_lt_last _).ne' (LS.injective hs).1
  have hclosed : IsClosed (range (LS (Fin.last (m + 1)))) :=
    ((LS.periodic _).compact_of_continuous Real.two_pi_pos.ne'
      (LS.contMDiff _).continuous).isClosed
  obtain ⟨T₀, -, hT₀, -, hT₀G, -⟩ := exists_endCut_of_thin hclosed.isOpen_compl hinj hloc hor TS
    hTS T₁ hT₁ slot low
    (fun i t => by rw [hlow' i, hLn]; exact ⟨hoff _ t, rfl⟩)
    (by
      rw [compl_compl]
      rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨1, (t, 0), by simp, TS.core _ t⟩)
    (fun x hx h => by
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
      rw [hLn] at ht
      exact mem_iUnion.2 ⟨_, t, hinj (hoff j t) hx ht⟩)
    (fun i y hy => by
      obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hT₁n _ hy
      rw [hlow' i]
      refine ⟨_, ⟨fun ⟨s, hs⟩ => ?_, mem_range_self p⟩, rfl⟩
      rw [← TS.core] at hs
      exact (Fin.castSucc_lt_last _).ne' (TS.injective hs).1)
    (fun j hj => absurd ⟨⟨j.castSucc.castSucc, fun ⟨k, hk⟩ => absurd (congrArg Fin.val hk)
      (show m + k.val ≠ j.val by omega)⟩, Fin.ext rfl⟩ hj)
  exact ⟨T₀, hT₀, fun j p => (hT₀G ⟨j.castSucc.castSucc, fun ⟨k, hk⟩ =>
    absurd (congrArg Fin.val hk) (show m + k.val ≠ j.val by omega)⟩ p).2⟩

/-- **The exterior of a smoothing at a crossing is glued to a band.**  For every tube of the
image of the link radially thinner than a given one: the gluing; for a class which is `1` on
the meridians the band is matched with the pair of pants times the circle, the fibre having value
`± 1`. -/
theorem exists_crossingGluing {m m₀ : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}
    (hbox : IsBox L a b Φ) {L₀ : Link (𝓡 3) R3 m₀} (h₀ : IsSmoothing L Φ L₀)
    {LS : Link (𝓡 3) S3 (m + 2)} {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {G : S3 → Y}
    {K : Link (𝓡 3) Y 1} (τ : Tube K) (s₁ s₂ : ℤˣ)
    (hLS : ∀ j t, LS j.castSucc.castSucc t = L.toSphere j t)
    (hc : ∀ t : ℝ, LS (Fin.last (m + 1)) t =
      stereoInv (Φ (0, 3 * Complex.exp (t * Complex.I))))
    (hinj : InjOn G (range (LS (Fin.last (m + 1))))ᶜ)
    (hloc : ∀ x ∉ range (LS (Fin.last (m + 1))), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ range (LS (Fin.last (m + 1))), o3.PreservesAt oY G x)
    (hGC : G '' (range (LS (Fin.last (m + 1))))ᶜ = (K.complement : Set Y))
    (hformula : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
      τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I))) :
    ∃ T₀ : Tube LS, T₀.PreservesOrientation o3 ∧
      ∀ {L' : Link (𝓡 3) Y (m + 1)} (T' : Tube L') {ε : ℝ}, 0 < ε →
      (∀ j t, L' j t = G (LS j.castSucc t)) →
      (∀ j t w, T' j (t, w) = G (T₀ j.castSucc (t, ε • Clasper.discShrink w))) →
      T'.PreservesOrientation oY →
      ∃ (L₀' : Link (𝓡 3) R3 m₀) (T₁ : Tube L₀'.toSphere) (B : TorusManifold)
        (Gl : TorusGluing (linkPiece T₁ o3) B (linkPiece (TubeTurn.id T' oY).tube oY)),
        L₀.IsotopicB L₀' ∧ T₁.PreservesOrientation o3 ∧ ConnectedSpace B.carrier ∧
        Gl.IsLinear ∧ (∀ i, ∃ j, Gl.inclH₁ (linkMeridian T₁ o3 i) =
          linkMeridian (TubeTurn.id T' oY).tube oY j) ∧
        ∀ c : (linkPiece (TubeTurn.id T' oY).tube oY).H →+ ℤ,
          (∀ j, c (linkMeridian (TubeTurn.id T' oY).tube oY j) = 1) →
            ∃ F : EndMatching B Pants.piece, (∃ R, F.IsLinear R) ∧
              IsUnit ((c.comp Gl.inclH₂)
                (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) := by
  classical
  obtain ⟨k, k', hk, -, hkr, hkdet, hkid, -, hks, -, hk', hl, hr⟩ := exists_squeeze
  have hkw : ∀ p, k p ∈ window := fun p => hkr.le ⟨p, rfl⟩
  obtain ⟨e, he, he5, hdecall⟩ := exists_deriv_turnHeightSq_neg
  obtain ⟨L₁, comp, base, hiso, hturn, hout, hapart, haxis, hkeptL, hdirL⟩ :=
    exists_turnsLink hbox h₀ he he5 hk hkw hkid hks hk'.continuousOn hl hr
  -- the box in the 3-sphere
  set Φs : ℝ × ℂ → S3 := stereoInv ∘ Φ with hΦs
  have hboxS := hbox.toSphere
  have S : SqueezedBox Φs k k' :=
    ⟨hboxS.contMDiffOn, hboxS.injOn, hboxS.bijective, hk, hkdet, hkw, hl, hr, hkid⟩
  have hwin : ∀ x, stereoInv x ∈ Φs '' window ↔ x ∈ Φ '' window := fun x => by
    rw [hΦs, image_comp, stereoInv_injective.mem_set_image]
  have hline : ∀ p, Φs (k p) ∈ L.toSphere.carrier ↔ p.2 = 1 ∨ p.2 = -1 := fun p => by
    rw [Link.carrier_toSphere, hΦs, comp_apply, stereoInv_injective.mem_set_image]
    constructor
    · intro h
      obtain ⟨l, t, ht⟩ := mem_iUnion.1 h
      rcases hbox.inter l t (k p) (hkw p) ht with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact Or.inl ((hks p 1 (Or.inl rfl)).1 h')
      · exact Or.inr ((hks p (-1) (Or.inr rfl)).1 h')
    · rintro (h | h)
      · obtain ⟨s, r, -, hseg⟩ := hbox.segment_one
        rw [show k p = ((k p).1, (1 : ℂ)) from Prod.ext rfl ((hks p 1 (Or.inl rfl)).2 h),
          hseg _ (hkw p).1]
        exact mem_iUnion.2 ⟨b, _, rfl⟩
      · obtain ⟨s, r, -, hseg⟩ := hbox.segment_neg_one
        rw [show k p = ((k p).1, (-1 : ℂ)) from Prod.ext rfl ((hks p (-1) (Or.inr rfl)).2 h),
          hseg _ (hkw p).1]
        exact mem_iUnion.2 ⟨a, _, rfl⟩
  have hturnS : ∀ p, Φs (k p) ∈ L₁.toSphere.carrier ↔ p ∈ modelTurns e := fun p => by
    rw [Link.carrier_toSphere, hΦs, comp_apply, stereoInv_injective.mem_set_image, hturn]
  have houtS : L₁.toSphere.carrier \ Φs '' window = L.toSphere.carrier \ Φs '' window := by
    rw [Link.carrier_toSphere, Link.carrier_toSphere, hΦs, image_comp,
      ← image_sdiff stereoInv_injective, ← image_sdiff stereoInv_injective, hout]
  have hcirc : range (LS (Fin.last (m + 1))) = Φs '' crossingCircle := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(0, 3 * Complex.exp (t * Complex.I)),
        ⟨rfl, by simp [Complex.norm_exp_ofReal_mul_I]⟩, (hc t).symm⟩
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
      obtain rfl : u = 0 := hu
      refine ⟨Complex.arg z, ?_⟩
      rw [hc, show (3 : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z by
        conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
        rw [show ‖z‖ = 3 from hz]
        norm_num]
      rfl
  -- the image of the link with a tube
  obtain ⟨TS, hTS, -⟩ := Tube.exists_preservesOrientation_sphereLinkingNumber_eq LS fun _ => 0
  obtain ⟨Ln, Tn, hLn, hTn, hTnS⟩ : ∃ (Ln : Link (𝓡 3) Y m) (Tn : Tube Ln),
      (∀ i t, Ln i t = G (L.toSphere i t)) ∧ Tn.PreservesOrientation oY ∧
      ∀ i p, Tn i p = G (TS i.castSucc.castSucc p) := by
    obtain ⟨L'', T'', hL'', hT''S, hT''⟩ := exists_imageTube TS hTS hinj hloc hor
    refine ⟨(TubeTurn.id T'' oY).link, (TubeTurn.id T'' oY).tube, fun i t => ?_,
      fun i x => hT'' i.castSucc x, fun i p => ?_⟩
    · rw [TubeTurn.link_apply, id, hL'', hLS]
    · rw [TubeTurn.tube_apply, id, hT''S]
  have hLnc : Ln.carrier = G '' L.toSphere.carrier := by
    simp only [Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext (hLn i))
  -- the sum
  obtain ⟨Tg, hTg, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq L₁.toSphere fun _ => 0
  rw [hcirc] at hinj hloc hor hGC
  obtain ⟨T, Sum, hT, hSum, Kc, hKc, hKcw, hKcout⟩ := S.exists_ballSum (L := L.toSphere)
    (oY := oY) Tg hTg hline he he5 (hdecall e he le_rfl) hturnS houtS comp base hapart
    (fun j s hs => (haxis j s hs).mono fun x hx => congrArg stereoInv hx) τ hinj hloc hor hGC
    hformula hLnc
  rw [← hcirc] at hinj hloc hor hGC
  have hfar : ∀ x, x ∉ Φ '' window →
      stereoInv x ∈ Sum.outside ∧ Sum.toFun (stereoInv x) = G (stereoInv x) := fun x hx =>
    hKcout _ fun h => hx ((hwin x).1 (hKcw h))
  -- the other components
  choose l hl' using fun i : {i // ∀ j, Sum.comp j ≠ i} =>
    hkeptL i.1 fun j => by rw [← hSum]; exact i.2 j
  have hlinj : Injective l := fun i i' e => Subtype.ext
    (L₁.injective (((hl' i 0).1.trans (by rw [e])).trans (hl' i' 0).1.symm)).1
  let kept : {i // ∀ j, Sum.comp j ≠ i} ↪ Fin m := ⟨l, hlinj⟩
  have hkept : ∀ i t, Sum.toFun (L₁.toSphere i.1 t) = Ln (kept i) t := fun i t => by
    rw [Link.toSphere_apply, (hfar _ (hl' i t).2).2, hLn, Link.toSphere_apply, (hl' i t).1]
    rfl
  obtain ⟨T₁, hT₁, hT₁n, hT₁k, hT₁f, hband⟩ := Sum.exists_bandTube Tn hTn kept hkept
  -- the tube of the crossing link pulled back
  obtain ⟨T₀, hT₀, hpull⟩ := exists_pullbackTube hinj hloc hor TS hTS
    (fun i t => (hLn i t).trans (congrArg G (hLS i t).symm)) T₁ hT₁ fun i y hy => by
      obtain ⟨p, rfl⟩ := hT₁n i hy
      exact ⟨_, mem_range_self p, (hTnS i p).symm⟩
  refine ⟨T₀, hT₀, fun {L'} T' {ε} hε hL' hT' hT'or => ?_⟩
  have hrad : ∀ j t w, (TubeTurn.id T' oY).tube j (t, w) =
      T₁ j (t, (ε * (√(1 + ‖w‖ ^ 2))⁻¹) • w) := fun j t w => by
    rw [TubeTurn.tube_apply, id, hT', hpull, Clasper.discShrink,
      OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  have hlink : (TubeTurn.id T' oY).link = Ln := Link.ext fun i t => by
    rw [TubeTurn.link_apply, id, hL', hLn, hLS]
  -- the gluing, for the thin tubes
  suffices key : ∀ (Lk : Link (𝓡 3) Y m) (Tk : Tube Lk), Lk = Ln → Tk.PreservesOrientation oY →
      (∀ j, ∃ σ : ℝ → ℝ, ∀ t w, 0 < σ ‖w‖ ∧ Tk j (t, w) = T₁ j (t, σ ‖w‖ • w)) →
      ∃ (T₂ : Tube L₁.toSphere) (B : TorusManifold)
        (Gl : TorusGluing (linkPiece T₂ o3) B (linkPiece Tk oY)),
        L₀.IsotopicB L₁ ∧ T₂.PreservesOrientation o3 ∧ ConnectedSpace B.carrier ∧
        Gl.IsLinear ∧ (∀ i, ∃ j, Gl.inclH₁ (linkMeridian T₂ o3 i) = linkMeridian Tk oY j) ∧
        ∀ c : (linkPiece Tk oY).H →+ ℤ, (∀ j, c (linkMeridian Tk oY j) = 1) →
          ∃ F : EndMatching B Pants.piece, (∃ R, F.IsLinear R) ∧
            IsUnit ((c.comp Gl.inclH₂)
              (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) from
    ⟨L₁, key _ _ hlink (fun i x => hT'or i.castSucc x) fun j =>
      ⟨fun r => ε * (√(1 + r ^ 2))⁻¹, fun t w => ⟨by positivity, hrad j t w⟩⟩⟩
  intro Lk Tk h hTk hσ
  have hsub : ∀ i, range (Tk i) ⊆ range (T₁ i) := by
    rintro i _ ⟨⟨t, w⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := hσ i
    exact ⟨_, (hσ t w).2.symm⟩
  subst h
  obtain ⟨T₂, B, Gl, hT₂, -, -, hlin, hslot, hseam, -, hend, hrange, hconn, hmer⟩ :=
    Sum.exists_gluing hT Tk hTk kept hkept (fun i => (hsub _).trans (hT₁k i))
      (fun j hj => (hsub j).trans (hT₁f j hj)) fun j => by
      obtain ⟨t₀, l₀, θ, r, hr₀, hθ, hnot, hev⟩ := hdirL j
      rw [← hSum] at hnot hev
      refine ⟨t₀, l₀, θ, r, hr₀, hθ, (hfar _ hnot).1, ?_⟩
      have hopen : ∀ᶠ t in 𝓝 t₀, L₁.toSphere (Sum.comp j) t ∉ Kc :=
        (L₁.toSphere.contMDiff _).continuous.continuousAt.eventually
          (hKc.isClosed.isOpen_compl.mem_nhds fun h => hnot ((hwin _).1 (hKcw h)))
      filter_upwards [hopen, hev] with t h1 h2
      rw [(hKcout _ h1).2, Link.toSphere_apply, h2, hLn, Link.toSphere_apply]
  exact ⟨T₂, B, Gl, hiso, hT₂, hconn, hlin, hmer,
    hband Tk hTk hσ T₂ B Gl hslot hseam hend hrange⟩

end SeibergWitten.TorsionSide

end
