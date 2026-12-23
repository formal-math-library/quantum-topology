/-
The push-off sign of a framed link changes when a crossing is smoothed.
-/
import Canon.Lemmas.Skein.LinkingSign.Class
import Canon.Lemmas.Skein.LinkingSign.ClosingCores
import Canon.Lemmas.Skein.LinkingSign.ClosingPictures
import Canon.Lemmas.Skein.LinkingSign.CrossEdges
import Canon.Lemmas.Skein.LinkingSign.CrossTriple
import Canon.Lemmas.Skein.LinkingSign.CutCores
import Canon.Lemmas.Skein.LinkingSign.CutDirections
import Canon.Lemmas.Skein.LinkingSign.Linkable
import Canon.Lemmas.Skein.LinkingSign.WellDefined

/-!
# The push-off sign at a crossing

A framed link of an oriented three-manifold which is null-homologous modulo two has a push-off
sign, the value of a linking transport on the upper edges of its bands
(`Skein.FramedLink.pushOffSign`).  This file compares the push-off signs of the three links of
a skein triple: the link with a crossing and its two smoothings.

The three links agree outside the box of the crossing, where they consist of bands which miss
the box and of two strips joining the four faces of the box
(`Skein.KauffmanSphere.IsCrossingCutM`); inside the box each of them joins the four faces in
pairs, by the two strands of the standard crossing or by the two bands of a standard smoothing.
For two of the three links whose pictures both continue the strips of one cut, a linking
transport of the first is turned, inside the box, into a linking transport of each of the two
which is the model cocycle of its picture up to a gauge
(`Skein.IsOrientedBall.exists_isLinkingTransport_of_model`).  The two transports agree off the
box, so in the product of the two push-off signs the factors outside the box cancel
(`Skein.KauffmanSphere.IsCrossingCutM.prod_segOn_outside_eq`), the gauges cancel on the edges
in the box (`Skein.IsOrientedBall.prod_segOn_boxStrip_mul`), and the product is the product of
the values of the two model cocycles on the edges of their strips: `-1` for the crossing and
`1` for a smoothing.

Two pictures need not continue the strips of one cut, but each of the three pictures continues
the strips of the cut or of the cut with its second strip reversed, and one of them continues
both; the comparison of the three links through it is
`Skein.KauffmanSphere.eq_neg_of_directed`.

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.pushOffSign_mul_pushOffSign`: the product of the push-off
  signs of two links which close one cut by model pictures.
* `Skein.IsSkeinTriple.pushOffSign_eq`: each of the two smoothings of a crossing of a framed
  link which is null-homologous modulo two has the push-off sign opposite to that of the link.
-/

open Set Function VanKampen

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

open CrossShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : E3 → M} {m : ℕ} {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M}
  {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-! ### The three model pictures -/

/-- The properties of the three model pictures used to implant them in a linking transport: the
set `K` is the set of the cores of the standard crossing or of one of its two smoothings, the
function `ν` is a cocycle on the paths off `K` with the value `-1` on the meridians of the four
stubs, the shell between the box and the cube meets `K` in the four half-axes, and `ν` is
trivial on the paths of the upper half of the shell. -/
theorem model_cocycle_properties {K : Set E3} {ν : ∀ a c : E3, Path a c → ℤˣ}
    (hm : (K = crossArcs ∧ ν = crossCocycle) ∨ (K = zeroArcs ∧ ν = zeroCocycle) ∨
      (K = inftyArcs ∧ ν = inftyCocycle)) :
    (K = crossArcs ∨ K = zeroArcs ∨ K = inftyArcs) ∧ IsCocycleOn Kᶜ ν ∧
      (∀ d, ν _ _ (shellMeridian d) = -1) ∧
      ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K = crossRegion (5 / 2) (5 / 2) 0 ∧
      ∀ {a b : E3} (p : Path a b), (∀ t, p t ∈ crossRegion (5 / 2) (5 / 2) 0) →
        (∀ t, 0 ≤ p t 2) → ν _ _ p = 1 := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl rfl, isCocycleOn_crossCocycle, crossCocycle_shellMeridian,
      cube_diff_crossBox_diff_crossArcs, fun p hp hz => crossCocycle_eq_one_of_nonneg p hp hz⟩
  · refine ⟨Or.inr (Or.inl rfl), isCocycleOn_zeroCocycle, zeroCocycle_shellMeridian,
      cube_diff_crossBox_diff_zeroArcs,
      fun p hp hz => zeroCocycle_eq_one_of_nonneg p (fun t => ?_) hz⟩
    have h := hp t
    rw [← cube_diff_crossBox_diff_zeroArcs] at h
    exact h.2
  · refine ⟨Or.inr (Or.inr rfl), isCocycleOn_inftyCocycle, inftyCocycle_shellMeridian,
      cube_diff_crossBox_diff_inftyArcs,
      fun p hp hz => inftyCocycle_eq_one_of_nonneg p (fun t => ?_) hz⟩
    have h := hp t
    rw [← cube_diff_crossBox_diff_inftyArcs] at h
    exact h.2

/-! ### Closings of a cut by a model picture -/

/-- The framed link `L` **closes a cut of a crossing by a model picture**: it is swept out by a
family of bands `b` glued from the bands away from the crossing, the two strips of the cut and
two strips `σ k` of the box, the centre lines of which are the part in the box of the set `K`
and the upper edges of which avoid `K`; the push-off sign of `b` with respect to a cocycle off
its centre lines is the product of the values of the cocycle on the upper edges of the bands
away from the crossing, of the strips of the cut and of the strips of the box; and the product
of the values of the function `ν` on the upper edges of the two strips of the box is `ε`. -/
def IsModelClosing (I : ModelWithCorners ℝ E H) (φ : E3 → M) (bZ : Fin m → ℝ × ℝ → M)
    (Λ : Fin 2 → ℝ × ℝ → M) (len lS lE : Fin 2 → ℝ) (dS dE : Fin 2 → Fin 4) (K : Set E3)
    (ν : ∀ a c : E3, Path a c → ℤˣ) (ε : ℤˣ) (L : FramedLink I M) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (π : Equiv.Perm (Fin 2))
    (σ : Fin 2 → ℝ × ℝ → E3),
    (L : Set M) = bandSet b ∧ (∀ k, IsBoxStrip (σ k) (dE k) (dS (π k))) ∧
    coreSet b = coreSet bZ ∪ (⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k)) ∪
      ⋃ k, (fun r : ℝ => φ (σ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4) ∧
    K ∩ crossBox = ⋃ k, (fun r : ℝ => σ k (r, 0)) '' Icc (-(9 / 4)) (9 / 4) ∧
    (∀ k, ∀ r ∈ Icc (-(5 / 2) : ℝ) (5 / 2), σ k (r, 1) ∉ K) ∧
    (∀ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ),
      hb.pushOffSign hΨ.toPathTransport =
        (∏ j, segOn Ψ (fun s => bZ j (s, 1)) 0 1) *
          (∏ k, segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4)) *
          ∏ k, segOn Ψ (fun r => φ (σ k (r, 1))) (-(5 / 2)) (5 / 2)) ∧
    ∏ k, segOn ν (fun r => σ k (r, 1)) (-(5 / 2)) (5 / 2) = ε

variable [IsManifold I ∞ M] [T2Space M]

/-- **Two closings of one cut.**  Let two framed links which are null-homologous modulo two
close one cut of a crossing, in an oriented connected three-manifold, by two of the three model
pictures.  Then the product of their push-off signs is the product of the values of the two
model cocycles on the upper edges of the strips of the box: a linking transport of the first
link is turned, inside the box, into a linking transport of each of the two links which is the
model cocycle of its picture up to a gauge; the two agree off the box, so the factors of the
two push-off signs outside the box cancel, and the gauges cancel on the edges in the box. -/
theorem IsCrossingCutM.pushOffSign_mul_pushOffSign [ConnectedSpace M]
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} (hφ : IsOrientedBall o φ)
    (hcores : ∀ q : E3, (∀ k, |q k| < 3) → q ∉ crossBox →
      (φ q ∈ coreSet bZ ∪ ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) ↔ q ∈ crossArcs))
    {K₁ K₂ : Set E3} {ν₁ ν₂ : ∀ a c : E3, Path a c → ℤˣ} {ε₁ ε₂ : ℤˣ}
    {L₁ L₂ : FramedLink I M}
    (hm₁ : (K₁ = crossArcs ∧ ν₁ = crossCocycle) ∨ (K₁ = zeroArcs ∧ ν₁ = zeroCocycle) ∨
      (K₁ = inftyArcs ∧ ν₁ = inftyCocycle))
    (hm₂ : (K₂ = crossArcs ∧ ν₂ = crossCocycle) ∨ (K₂ = zeroArcs ∧ ν₂ = zeroCocycle) ∨
      (K₂ = inftyArcs ∧ ν₂ = inftyCocycle))
    (h₁ : IsModelClosing I φ bZ Λ len lS lE dS dE K₁ ν₁ ε₁ L₁)
    (h₂ : IsModelClosing I φ bZ Λ len lS lE dS dE K₂ ν₂ ε₂ L₂)
    (hn₁ : L₁.IsNull) (hn₂ : L₂.IsNull) :
    L₁.pushOffSign * L₂.pushOffSign = ε₁ * ε₂ := by
  obtain ⟨hK₁, hν₁, hmer₁, hR₁, hup₁⟩ := model_cocycle_properties hm₁
  obtain ⟨hK₂, hν₂, hmer₂, hR₂, hup₂⟩ := model_cocycle_properties hm₂
  obtain ⟨n₁, b₁, hb₁, π₁, σ₁, hL₁, hσ₁, hcs₁, hKσ₁, hoff₁, hP₁, hval₁⟩ := h₁
  obtain ⟨n₂, b₂, hb₂, π₂, σ₂, hL₂, hσ₂, hcs₂, hKσ₂, hoff₂, hP₂, hval₂⟩ := h₂
  have hinj : InjOn φ standardBall := hφ.2.2
  -- the centre lines of the two closings in the cube and off the box
  have hcore₁ : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b₁ ↔ q ∈ K₁) := fun q hq => by
    rw [hcs₁]
    exact hcut.apply_mem_closing_iff hinj hcores π₁ hσ₁ hK₁ hKσ₁ hq
  have hcore₂ : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b₂ ↔ q ∈ K₂) := fun q hq => by
    rw [hcs₂]
    exact hcut.apply_mem_closing_iff hinj hcores π₂ hσ₂ hK₂ hKσ₂ hq
  have hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b₁ ↔ x ∈ coreSet b₂) := fun x hx => by
    rw [hcs₁, hcs₂]
    exact mem_closing_iff_mem_closing hσ₁ hσ₂ hx
  -- a linking transport of the first closing, and its two implants
  obtain ⟨τ, hτ⟩ := hb₁.exists_isLinkingTransport o hE (hn₁ n₁ b₁ hb₁ hL₁)
  have hlink : IsLinkingTransport b₁ τ.isCocycleOn_toCocycle.toPathTransport := by
    rw [τ.toPathTransport_toCocycle]
    exact hτ
  obtain ⟨Ψ₁, hΨ₁, u₁, hlink₁, hag₁, hg₁, -⟩ := hφ.exists_isLinkingTransport_of_model hE hb₁
    hb₁ hK₁ hν₁ hmer₁ hcore₁ (fun _ _ => Iff.rfl) τ.isCocycleOn_toCocycle hlink
  obtain ⟨Ψ₂, hΨ₂, u₂, hlink₂, hag₂, hg₂, -⟩ := hφ.exists_isLinkingTransport_of_model hE hb₁
    hb₂ hK₂ hν₂ hmer₂ hcore₂ hout τ.isCocycleOn_toCocycle hlink
  rw [FramedLink.pushOffSign_eq o hE hn₁ hb₁ hL₁ hlink₁,
    FramedLink.pushOffSign_eq o hE hn₂ hb₂ hL₂ hlink₂, hP₁ Ψ₁ hΨ₁, hP₂ Ψ₂ hΨ₂]
  -- the two implants agree off the box
  have hagree : ∀ {a c : M} (p : Path a c),
      (∀ t, p t ∈ {x | x ∉ coreSet b₁ ∧ x ∉ φ '' crossBox}) → Ψ₁ _ _ p = Ψ₂ _ _ p :=
    fun p hp => (hag₁ p hp).trans (hag₂ p hp).symm
  -- the upper edges of the bands and of the strips of the cut are off the centre lines
  have hoffcore : ∀ x, x ∉ φ '' crossBox → x ∉ coreSet bZ →
      x ∉ ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) → x ∉ coreSet b₁ := by
    intro x hx h1 h2
    rw [hcs₁, mem_closing_iff_of_notMem hσ₁ hx]
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  have hbZ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      bZ j (s, 1) ∈ {x | x ∉ coreSet b₁ ∧ x ∉ φ '' crossBox} := by
    intro j s _
    have hx : bZ j (s, 1) ∉ φ '' crossBox := hcut.band_notMem j s 1 (by simp)
    refine ⟨hoffcore _ hx (hcut.isBandFamily.notMem_coreSet j s (by simp) one_ne_zero) ?_, hx⟩
    intro h
    obtain ⟨k, x, hx, hxe⟩ := mem_iUnion.1 h
    exact hcut.ne_band k x 0 j s 1 hx.1 hx.2 (by simp) (by simp) hxe
  have hΛ : ∀ k x, 0 < x → x < len k →
      Λ k (x, 1) ∈ {x | x ∉ coreSet b₁ ∧ x ∉ φ '' crossBox} := by
    intro k x hx0 hx1
    have hx : Λ k (x, 1) ∉ φ '' crossBox := hcut.notMem k x 1 hx0 hx1 (by simp)
    refine ⟨hoffcore _ hx ?_ ?_, hx⟩
    · rintro ⟨j, s, hs⟩
      exact hcut.ne_band k x 1 j s 0 hx0.le hx1.le (by simp) (by simp) hs.symm
    · intro h
      obtain ⟨k', x', hx', hxe⟩ := mem_iUnion.1 h
      have := (hcut.inj k' k x' x 0 1 hx'.1 hx'.2 hx0.le hx1.le (by simp) (by simp) hxe).2.2
      exact zero_ne_one this
  have hout_eq := hcut.prod_segOn_outside_eq hinj hagree hbZ hΛ
  -- the values on the edges in the box
  have hS : ∀ q ∈ crossRegion (5 / 2) (5 / 2) 0, φ q ∉ coreSet b₁ := by
    intro q hq
    rw [← hR₁] at hq
    exact fun h => hq.2 ((hcore₁ q hq.1.1).1 h)
  have hbox := hφ.prod_segOn_boxStrip_mul hS
    (fun p hp => hagree p fun t => ⟨fun h => hp t (Or.inl h), fun h => hp t (Or.inr h)⟩)
    hR₁ hR₂ hg₁ hg₂ hup₁ hup₂ π₁ π₂ hσ₁ hσ₂ hoff₁ hoff₂
  rw [hval₁, hval₂] at hbox
  rw [hout_eq, mul_mul_mul_comm, Int.units_mul_self, one_mul, hbox]

/-- **The link with the crossing closes a cut.**  If every strip of a cut of a crossing ends on
the face of the box opposite to a face on which a strip begins, a framed link swept out by the
bands away from the crossing, the strips of the cut and the standard crossing in the box closes
the cut by the model picture of the crossing, with the edge value `-1`. -/
theorem IsCrossingCutM.isModelClosing_crossing [FiniteDimensional ℝ E]
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) {o : Manifold.Orientation I M}
    (hφ : IsOrientedBall o φ) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
      φ '' (crossingTangle ∩ crossBox))
    (π : Equiv.Perm (Fin 2)) (hopp : ∀ k, dS (π k) = dE k + 2) :
    IsModelClosing I φ bZ Λ len lS lE dS dE crossArcs crossCocycle (-1) L := by
  have hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p) :=
    fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hφ p).1
  have hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p) :=
    fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hφ p
  obtain ⟨n, b, hb, hset, hcs, hP⟩ :=
    hcut.exists_isBandFamily_closing_boxStrand hφ.1 hφ.2.2 hder hint π hopp
  have hpar := parity_of_ne (fun e => absurd (hcut.finish_injective e) (by decide))
    fun e => hcut.start_ne_finish (π 0) 1 ((hopp 0).trans e)
  exact ⟨n, b, hb, π, fun k q => boxStrand (dE k) (strandShift q.1, q.2), hL.trans hset.symm,
    fun k => by rw [hopp k]; exact isBoxStrip_boxStrand (dE k), hcs,
    hcut.crossArcs_inter_crossBox π hopp,
    fun k r _ => boxStrand_notMem_crossArcs _ _ one_ne_zero, hP,
    prod_segOn_crossCocycle_boxStrand hpar⟩

/-- **A smoothing closes a cut.**  Let `μ` be the pairing of the four faces of the box by a
smoothing `T` of the crossing, with cores `C` and model cocycle `ν`, and let every strip of a
cut end on a face paired with a face on which a strip begins.  A framed link swept out by the
bands away from the crossing, the strips of the cut and the smoothing in the box closes the cut
by the model picture of the smoothing, with the edge value `1`. -/
theorem IsCrossingCutM.isModelClosing_smoothing [FiniteDimensional ℝ E]
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) {o : Manifold.Orientation I M}
    (hφ : IsOrientedBall o φ) {T C : Set E3} {ν : ∀ a c : E3, Path a c → ℤˣ}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs ∧ ν = zeroCocycle) ∨
      (T = inftySmoothing ∧ C = inftyArcs ∧ ν = inftyCocycle))
    {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hpair : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
      T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))))
    {L : FramedLink I M}
    (hL : (L : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
      φ '' (T ∩ crossBox))
    (π : Equiv.Perm (Fin 2)) (hπ : ∀ k, dS (π k) = μ (dE k)) :
    IsModelClosing I φ bZ Λ len lS lE dS dE C ν 1 L := by
  have hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p) :=
    fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hφ p).1
  have hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p) :=
    fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hφ p
  obtain ⟨n, b, hb, hset, hcs, hP⟩ :=
    hcut.exists_isBandFamily_closing_smoothing hφ.1 hφ.2.2 hder hint π hμ hpair hπ
  have hperp : ∀ k, dS (π k) = dE k + 1 ∨ dS (π k) = dE k + 3 := fun k => by
    rw [hπ k]
    exact hμ _
  have hν : ∀ {a b : E3} (p : Path a b), (∀ t, p t ∉ C) → (∀ t, 0 ≤ p t 2) →
      ν _ _ p = 1 := by
    rcases hT with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact fun p hp hz => zeroCocycle_eq_one_of_nonneg p hp hz
    · exact fun p hp hz => inftyCocycle_eq_one_of_nonneg p hp hz
  refine ⟨n, b, hb, π, fun k => smoothingStrip (axis (dE k)) (axis (dS (π k))),
    hL.trans hset.symm, fun k => isBoxStrip_smoothingStrip (hperp k), hcs,
    hcut.smoothingArcs_inter_crossBox π hμ hpair hπ, fun k r _ => ?_, hP,
    Finset.prod_eq_one fun k _ => ?_⟩
  · change smoothingStrip (axis (dE k)) (axis (dS (π k))) (r, 1) ∉ C
    rw [hπ k]
    exact smoothingStrip_notMem_of_pairing hμ hpair (dE k) r (by norm_num)
  · change segOn ν (fun r => smoothingStrip (axis (dE k)) (axis (dS (π k))) (r, 1))
      (-(5 / 2)) (5 / 2) = 1
    rw [hπ k]
    exact segOn_smoothingStrip_eq_one hμ hpair hν (dE k) (θ := id) continuousOn_id
      (by norm_num)

end KauffmanSphere

open KauffmanSphere CrossShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The push-off sign changes at a smoothing.**  In an oriented connected three-manifold, each
of the two smoothings of a crossing of a framed link which is null-homologous modulo two has
the push-off sign opposite to that of the link. -/
theorem IsSkeinTriple.pushOffSign_eq [ConnectedSpace M] (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li)
    (hL : Lp.IsNull) :
    L0.pushOffSign = -Lp.pushOffSign ∧ Li.pushOffSign = -Lp.pushOffSign := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  -- the three links are null-homologous modulo two
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨e0, ei⟩ := FramedLink.modTwoClass_skeinTriple h x
  have hp1 := (FramedLink.modTwoClass_eq_one_iff_isNull x Lp).2 hL
  have hL0n : L0.IsNull := (FramedLink.modTwoClass_eq_one_iff_isNull x L0).1 (e0.trans hp1)
  have hLin : Li.IsNull := (FramedLink.modTwoClass_eq_one_iff_isNull x Li).1 (ei.trans hp1)
  -- the three links on one cut, and the pairings of the two smoothings
  obtain ⟨φ, m, bZ, Λ, len, lS, lE, dS, dE, hφ, hcut, hLp, hL0, hLi, hcores⟩ :=
    h.exists_isCrossingCutM_coreSet
  obtain ⟨μ₀, hμ₀₀, hμ₀, hpair₀⟩ := exists_pairing_of_smoothing (T := zeroSmoothing)
    (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨μi, hμii, hμi, hpairi⟩ := exists_pairing_of_smoothing (T := inftySmoothing)
    (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  -- two of the three links whose pictures are directed for one cut with the same strips
  have key : ∀ {Λ' : Fin 2 → ℝ × ℝ → M} {lS' lE' : Fin 2 → ℝ} {dS' dE' : Fin 2 → Fin 4},
      IsCrossingCutM I φ bZ Λ' len lS' lE' dS' dE' →
      (⋃ k, Λ' k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) =
        ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1) →
      (⋃ k, (fun x : ℝ => Λ' k (x, 0)) '' Icc 0 (len k)) =
        ⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k) →
      (IsDirected dS' dE' (fun d => d + 2) → IsDirected dS' dE' μ₀ →
        Lp.pushOffSign * L0.pushOffSign = -1) ∧
      (IsDirected dS' dE' (fun d => d + 2) → IsDirected dS' dE' μi →
        Lp.pushOffSign * Li.pushOffSign = -1) ∧
      (IsDirected dS' dE' μ₀ → IsDirected dS' dE' μi →
        L0.pushOffSign * Li.pushOffSign = 1) := by
    intro Λ' lS' lE' dS' dE' hc hU hUc
    rw [← hU] at hLp hL0 hLi
    rw [← hUc] at hcores
    have hp : ∀ π : Equiv.Perm (Fin 2), (∀ k, dS' (π k) = dE' k + 2) →
        IsModelClosing I φ bZ Λ' len lS' lE' dS' dE' crossArcs crossCocycle (-1) Lp :=
      fun π hπ => hc.isModelClosing_crossing hφ hLp π hπ
    have h0 : ∀ π : Equiv.Perm (Fin 2), (∀ k, dS' (π k) = μ₀ (dE' k)) →
        IsModelClosing I φ bZ Λ' len lS' lE' dS' dE' zeroArcs zeroCocycle 1 L0 :=
      fun π hπ => hc.isModelClosing_smoothing hφ (Or.inl ⟨rfl, rfl, rfl⟩) hμ₀ hpair₀ hL0 π hπ
    have hi : ∀ π : Equiv.Perm (Fin 2), (∀ k, dS' (π k) = μi (dE' k)) →
        IsModelClosing I φ bZ Λ' len lS' lE' dS' dE' inftyArcs inftyCocycle 1 Li :=
      fun π hπ => hc.isModelClosing_smoothing hφ (Or.inr ⟨rfl, rfl, rfl⟩) hμi hpairi hLi π hπ
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩
      rw [hc.pushOffSign_mul_pushOffSign hE hφ hcores (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hp π₁ hπ₁) (h0 π₂ hπ₂) hL hL0n, mul_one]
    · rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩
      rw [hc.pushOffSign_mul_pushOffSign hE hφ hcores (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (hp π₁ hπ₁) (hi π₂ hπ₂) hL hLin, mul_one]
    · rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩
      rw [hc.pushOffSign_mul_pushOffSign hE hφ hcores (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (h0 π₁ hπ₁) (hi π₂ hπ₂) hL0n hLin, mul_one]
  -- the cut and the cut with its second strip reversed
  have k1 := key hcut rfl rfl
  have k2 := key hcut.reverse (iUnion_image_reverse Λ len) (iUnion_image_core_reverse Λ len)
  refine eq_neg_of_directed hcut.start_injective hcut.finish_injective hcut.start_ne_finish
    hμ₀ hμ₀₀ hμi hμii (pairing_ne hμ₀ hpair₀ hpairi) ?_ ?_ ?_
  · rintro dS' dE' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact k1.1
    · exact k2.1
  · rintro dS' dE' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact k1.2.1
    · exact k2.2.1
  · rintro dS' dE' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact k1.2.2
    · exact k2.2.2

end Skein
