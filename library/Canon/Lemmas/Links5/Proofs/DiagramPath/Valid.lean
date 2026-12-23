import Canon.Lemmas.Links5.Proofs.DiagramPath.Member
import Canon.Lemmas.Links5.Proofs.DiagramPath.Openness

/-!
# Embedded systems of curves and squares are ribbon graphs

Smooth framed curves and smooth squares in space that are embedded, apart from the ends of arcs at
the places of squares, form a ribbon graph.

## Main definitions

* `Links5.DiagramPath.Meets`: where the arcs of a diagram meet its squares.
* `Links5.DiagramPath.IsAttachedBy`: velocity and framing of an arc at a place of a square.

## Main statements

* `Links5.DiagramPath.isValid_of_isEmbedded`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.DiagramPath

universe u v

open Canon Canon.Skein Canon.Skein.RibbonLevel

variable {V : Type u} {X Y : SkeinObject V (𝓡 2) Plane} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] (T : SkeinDiagram X Y)

/-- Where the strands of a diagram meet its squares: in the places at which arcs end. -/
def Meets : Fin T.graph.numLoops ⊕ Fin T.graph.numEdges → Fin T.graph.numCoupons → ℝ → ℝ × ℝ → Prop
  | .inl _, _, _, _ => False
  | .inr i, c, t, q => ∃ (b : Fin 2) (p : (T.graph.label c).Port),
      diagramStop T (i, b) = .inl ⟨c, p⟩ ∧ t = ((b : ℕ) : ℝ) ∧ q = (T.graph.label c).portPoint p

/-- The velocity and the framing of an arc at a place of a square with the differential `D`. -/
def IsAttachedBy {l : CouponLabel V (CouponColour V)} (p : l.Port) (D : ℝ × ℝ →L[ℝ] Point)
    (v f : Point) : Prop :=
  ∃ a e : ℝ, 0 < (if (l.portEnd p).2 then a else -a) ∧ a * e < 0 ∧ v = a • D (0, 1) ∧
    f = e • D (1, 0)

variable {T} {A : Type*} [TopologicalSpace A]
  {S : Family A (Fin T.graph.numLoops ⊕ Fin T.graph.numEdges) (Fin T.graph.numCoupons) Point}
  {a : A}
  {loop : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge : Fin T.graph.numEdges → ℝ → Point × Point}
  {square : Fin T.graph.numCoupons → ℝ × ℝ → Point}

/-- **An embedded system of smooth curves and squares** with the stops of a diagram is a ribbon
graph. -/
theorem isValid_of_isEmbedded (h : S.IsEmbedded (fun i => i.isLeft = true) (Meets T) a)
    (hL : ∀ i, ContDiff ℝ ∞ (loop i)) (hE : ∀ i, ContDiffOn ℝ ∞ (edge i) (Icc 0 1))
    (hC : ∀ c, ContDiff ℝ ∞ (square c)) (hper : ∀ i, Periodic (loop i) 1)
    (eL : ∀ i t, loop i t = (S.curve (.inl i) a t, S.framing (.inl i) a t))
    (eE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i t = (S.curve (.inr i) a t, S.framing (.inr i) a t))
    (eC : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, square c q = S.square c a q)
    (hs : ∀ i, ∀ b : Fin 2, ∀ p, diagramStop T (i, b) = .inl p →
      S.curve (.inr i) a ((b : ℕ) : ℝ) = S.square p.1 a ((T.graph.label p.1).portPoint p.2) ∧
        IsAttachedBy p.2 (S.squareDeriv p.1 a ((T.graph.label p.1).portPoint p.2))
          (S.velocity (.inr i) a ((b : ℕ) : ℝ)) (S.framing (.inr i) a ((b : ℕ) : ℝ))) :
    (pieces T loop edge square).IsValid := by
  have hvE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (edge i u).1) (Icc 0 1) t
      (1 : ℝ) : Point) = S.velocity (.inr i) a t := fun i t ht => by
    have := ((S.hasDerivAt_curve (.inr i) a t).hasDerivWithinAt (s := Icc 0 1)).congr
      (fun u hu => congrArg Prod.fst (eE i u hu)) (congrArg Prod.fst (eE i t ht))
    rw [← this.derivWithin (uniqueDiffOn_Icc one_pos t ht), ← fderivWithin_derivWithin,
      ← mfderivWithin_eq_fderivWithin]
    rfl
  have hvC : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (square c) q :
      ℝ × ℝ →L[ℝ] Point) = S.squareDeriv c a q := fun c q hq => by
    rw [differential, mfderiv_eq_fderiv]
    exact fderiv_eq_of_eqOn hq ((hC c).differentiable (by simp) q).hasFDerivAt
      (S.hasFDerivAt_square c a q) (eC c)
  have hfr : ∀ i t, loop i (Int.fract t) = loop i t := fun i t => by
    simpa using (hper i).sub_zsmul_eq ⌊t⌋ (x := t)
  have hI : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hL1 : ∀ i t, (loop i t).1 = S.curve (.inl i) a (Int.fract t) := fun i t => by
    rw [← hfr, eL]
  have hL2 : ∀ i t, (loop i t).2 = S.framing (.inl i) a (Int.fract t) := fun i t => by
    rw [← hfr, eL]
  have hvL : ∀ i t, deriv (fun u => (loop i u).1) t = S.velocity (.inl i) a (Int.fract t) :=
    fun i t => by
      rw [← (S.hasDerivAt_curve (.inl i) a (Int.fract t)).deriv, show S.curve (.inl i) a =
        fun u => (loop i u).1 from funext fun u => (congrArg Prod.fst (eL i u)).symm, Int.fract,
        ← deriv_comp_sub_const]
      exact congrArg (deriv · t) (funext fun u => congrArg Prod.fst
        (by simpa using ((hper i).sub_zsmul_eq ⌊t⌋ (x := u)).symm))
  have hE2 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (edge i t).2 = S.framing (.inr i) a t := fun i t ht => by
    rw [eE i t ht]
  have hend : ∀ i c t, t ∈ Icc (0 : ℝ) 1 → ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (edge i t).1 = square c q →
      Meets T (.inr i) c t q := fun i c t ht q hq e =>
    h.meets _ _ t ht q hq (by rw [← eC c q hq, ← e, eE i t ht])
  refine {
    isFramedLinkBand := ⟨fun i => contMDiff_framed.comp (hL i).contMDiff,
      fun i t => congrArg framed (hper i t), fun i j s t e => ?_, fun i t => ?_⟩
    smooth_edge := fun i => contMDiff_framed.comp_contMDiffOn (hE i).contMDiffOn
    independent_edge := fun i t ht => ?_
    smooth_coupon := fun c => (hC c).contMDiff
    immersed_coupon := fun c q hq => ?_
    injOn_edge := ?_
    injOn_coupon := ?_
    loop_ne_edge := fun i j s t ht e => ?_
    loop_notMem_coupon := ?_
    edge_notMem_coupon := ?_
    free_notMem := ?_
    port_used := ?_
    attached := fun i b c p hp => ?_ }
  · have e' : S.curve (.inl i) a (Int.fract s) = S.curve (.inl j) a (Int.fract t) :=
      (hL1 i s).symm.trans (Eq.trans e (hL1 j t))
    obtain ⟨h1, h2⟩ := h.curves _ _ _ (hI s) _ (hI t) e'
    refine ⟨Sum.inl_injective h1, ⌊t⌋ - ⌊s⌋, ?_⟩
    have h3 : Int.fract s = Int.fract t := h2.resolve_right fun h3 => h3.2.not_lt (abs_lt.2
      ⟨by linarith [Int.fract_nonneg s, Int.fract_lt_one t],
        by linarith [Int.fract_nonneg t, Int.fract_lt_one s]⟩)
    rw [Int.fract, Int.fract] at h3
    push_cast
    linarith
  · have h1 := h.independent (.inl i) _ (hI t)
    rw [← hvL i t, ← hL2 i t, ← curveVelocity_eq_deriv] at h1
    exact h1
  · have := h.independent (.inr i) t ht
    rw [← hvE i t ht, ← hE2 i t ht] at this
    exact this
  · have := h.immersed c q hq
    rw [← hvC c q hq] at this
    exact this
  · rintro ⟨i, t⟩ ht ⟨j, t'⟩ ht' e
    have e' : S.curve (.inr i) a t = S.curve (.inr j) a t' :=
      (congrArg Prod.fst (eE i t ht)).symm.trans (Eq.trans e (congrArg Prod.fst (eE j t' ht')))
    obtain ⟨h1, h2⟩ := h.curves _ _ _ ht _ ht' e'
    exact Prod.ext (Sum.inr_injective h1) (h2.resolve_right fun h3 => Bool.false_ne_true h3.1)
  · rintro ⟨c, q⟩ hq ⟨d, q'⟩ hq' e
    obtain ⟨h1, h2⟩ := h.squares c d q hq q' hq'
      ((eC c q hq).symm.trans (Eq.trans e (eC d q' hq')))
    exact Prod.ext h1 h2
  · exact Sum.inl_ne_inr (h.curves (.inl i) (.inr j) _ (hI s) t ht
      ((hL1 i s).symm.trans (Eq.trans e (congrArg Prod.fst (eE j t ht))))).1
  · rintro i s c ⟨q, hq, e⟩
    exact h.meets (.inl i) c _ (hI s) q hq ((hL1 i s).symm.trans (Eq.trans e.symm (eC c q hq)))
  · rintro i t ht c ⟨q, hq, e⟩
    obtain ⟨b, -, -, rfl, -⟩ := hend i c t (Ioo_subset_Icc_self ht) q hq e.symm
    fin_cases b <;> simp at ht
  · rintro ⟨i, b⟩ hn c ⟨q, hq, e⟩
    obtain ⟨b', p, hp, hb, rfl⟩ := hend i c _ (arcEnd_mem_Icc b) q hq e.symm
    exact hn ⟨⟨c, p⟩, e.symm⟩
  · rintro ⟨c, p⟩
    obtain ⟨⟨i, b⟩, hi⟩ := diagramStop_surjective T (.inl ⟨c, p⟩)
    exact ⟨(i, b), (congrArg Prod.fst (eE i _ (arcEnd_mem_Icc b))).trans
      ((hs i b _ hi).1.trans (eC c _ ((T.graph.label c).portPoint_mem p)).symm)⟩
  · obtain ⟨b', p', hp', hb, hq⟩ := hend i c _ (arcEnd_mem_Icc b) _
      ((T.graph.label c).portPoint_mem p) hp
    obtain rfl : b = b' := Fin.ext (Nat.cast_injective hb)
    obtain rfl := (T.graph.label c).portPoint_injective hq
    obtain ⟨-, h1, h2⟩ := diagramStop_spec T (i, b)
    obtain ⟨-, x, e, hx, hxe, hv, hf⟩ := hs i b _ hp'
    rw [hp'] at h1 h2
    refine ⟨h2, h1.symm, x, e, hx, hxe, ?_, ?_⟩
    · exact (hvE i _ (arcEnd_mem_Icc b)).trans (hv.trans (congrArg (x • ·)
        (DFunLike.congr_fun (hvC c _ ((T.graph.label c).portPoint_mem p)) _).symm))
    · exact (hE2 i _ (arcEnd_mem_Icc b)).trans (hf.trans (congrArg (e • ·)
        (DFunLike.congr_fun (hvC c _ ((T.graph.label c).portPoint_mem p)) _).symm))

end Links5.DiagramPath
