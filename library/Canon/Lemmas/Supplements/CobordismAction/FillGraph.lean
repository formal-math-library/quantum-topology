import Canon.Lemmas.CobordismSingularities.LevelProduct
import Canon.Lemmas.Supplements.CobordismAction.Fillings
import Canon.Lemmas.Supplements.CobordismAction.PictureBord
import Canon.Lemmas.Supplements.CobordismAction.StrandDatum

/-!
# Filling the strands and beads of a framed three-manifold

The strands of a framed three-manifold with strands and beads, whose tubes are removed, are filled
by discs, and the beads by balls.  Near the walls of the tubes the manifold is the product of the
strands or beads with the other half of the disc or ball, and so the union is smooth.

## Main definitions

* `CobordismSingularities.fillGraph`: the graph of the filled manifold.

## Main results

* `CobordismSingularities.mem_levelProduct_cap_iff`: near a strand the regular part is the product
  with the disc.
* `CobordismSingularities.mem_levelProduct_ball_iff_of_nonneg`,
  `CobordismSingularities.mem_levelProduct_ball_iff_of_nonpos`: near a bead the regular part and the
  filled strands are the product with the ball.
-/

open Function HigherBord Supplements
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {V E : Type} (s t : E → V) {l : ℕ}

/-- The regular part of a manifold with strands and beads as a subset of the graph space of framed
bordisms. -/
def strandComplement (G : Set (StratumGraph 3 0 PUnit l)) : Set (FramedGraph l) :=
  {z | ((z.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, z.2.snd⟩) : StratumGraph 3 0 PUnit l) ∈ G}

/-- The manifold with the regular part `G₀`, the strands `G₂` and the beads `G₃`, filled by the
discs and balls, which are at the radial coordinates up to zero. -/
def fillGraph (G₀ : Set (StratumGraph 3 0 PUnit l)) (G₂ : Set (StratumGraph 3 2 V l))
    (G₃ : Set (StratumGraph 3 3 E l)) : Set (FramedGraph l) :=
  strandComplement G₀ ∪
    {z | z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame G₂ ∧ z.1.1.1 1 ≤ 0} ∪
      {z | z ∈ levelProduct Fin.val ballEquation ballFrame G₃ ∧ z.1.1.1 0 ≤ 0}

/-- Filling commutes with restriction along maps of extended simplices. -/
theorem fillGraph_preimage {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (G₀ : Set (StratumGraph 3 0 PUnit l)) (G₂ : Set (StratumGraph 3 2 V l))
    (G₃ : Set (StratumGraph 3 3 E l)) :
    fillGraph (GraphInf.map f ⁻¹' G₀) (GraphInf.map f ⁻¹' G₂) (GraphInf.map f ⁻¹' G₃) =
      GraphInf.map f ⁻¹' fillGraph G₀ G₂ G₃ := by
  rw [fillGraph, levelProduct_preimage, levelProduct_preimage]
  rfl

/-- Filling commutes with cutting down in the times and the parameter. -/
theorem fillGraph_inter (B : Set ((Fin 3 → ℝ) × ExtSimplex l))
    (G₀ : Set (StratumGraph 3 0 PUnit l)) (G₂ : Set (StratumGraph 3 2 V l))
    (G₃ : Set (StratumGraph 3 3 E l)) :
    fillGraph (G₀ ∩ {z | z.1.1.2 ∈ B}) (G₂ ∩ {z | z.1.1.2 ∈ B}) (G₃ ∩ {z | z.1.1.2 ∈ B}) =
      fillGraph G₀ G₂ G₃ ∩ {z | z.1.1.2 ∈ B} := by
  rw [fillGraph, levelProduct_inter, levelProduct_inter]
  ext z
  constructor
  · rintro ((⟨h, hB⟩ | ⟨⟨h, hB⟩, h'⟩) | ⟨⟨h, hB⟩, h'⟩)
    · exact ⟨Or.inl (Or.inl h), hB⟩
    · exact ⟨Or.inl (Or.inr ⟨h, h'⟩), hB⟩
    · exact ⟨Or.inr ⟨h, h'⟩, hB⟩
  · rintro ⟨(h | ⟨h, h'⟩) | ⟨h, h'⟩, hB⟩
    · exact Or.inl (Or.inl ⟨h, hB⟩)
    · exact Or.inl (Or.inr ⟨⟨h, hB⟩, h'⟩)
    · exact Or.inr ⟨⟨h, hB⟩, h'⟩

/-- Filling commutes with unions. -/
theorem fillGraph_iUnion {ι : Sort*} (G₀ : ι → Set (StratumGraph 3 0 PUnit l))
    (G₂ : ι → Set (StratumGraph 3 2 V l)) (G₃ : ι → Set (StratumGraph 3 3 E l)) :
    fillGraph (⋃ β, G₀ β) (⋃ β, G₂ β) (⋃ β, G₃ β) = ⋃ β, fillGraph (G₀ β) (G₂ β) (G₃ β) := by
  rw [fillGraph, levelProduct_iUnion, levelProduct_iUnion]
  ext z
  simp only [fillGraph, strandComplement, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ((⟨β, h⟩ | ⟨⟨β, h⟩, h'⟩) | ⟨⟨β, h⟩, h'⟩)
    · exact ⟨β, Or.inl (Or.inl h)⟩
    · exact ⟨β, Or.inl (Or.inr ⟨h, h'⟩)⟩
    · exact ⟨β, Or.inr ⟨h, h'⟩⟩
  · rintro ⟨β, (h | ⟨h, h'⟩) | ⟨h, h'⟩⟩
    · exact Or.inl (Or.inl ⟨β, h⟩)
    · exact Or.inl (Or.inr ⟨⟨β, h⟩, h'⟩)
    · exact Or.inr ⟨⟨β, h⟩, h'⟩

/-! ### Coordinates -/

/-- The coordinates of a link, on a vector of finitely many coordinates. -/
theorem linkEmb_extendZero_eq_extend {k i r : ℕ} (h : i ≤ k) (w : Fin r → ℝ) :
    linkEmb k i (extendZero r w) = extend (fun p : Fin r => linkCoord k i p) w 0 := by
  have hinj : Injective fun p : Fin r => linkCoord k i p :=
    (linkCoord_injective h).comp Fin.val_injective
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [linkEmb_apply_linkCoord h]
    by_cases hq : q < r
    · exact (dif_pos hq).trans (hinj.extend_apply w 0 ⟨q, hq⟩).symm
    · rw [extend_apply']
      · exact dif_neg hq
      · rintro ⟨q', hq'⟩
        exact hq (linkCoord_injective h hq' ▸ q'.2)
  · rw [linkEmb_eq_zero (not_exists.1 hp), extend_apply']
    · rfl
    · exact fun ⟨q, hq⟩ => hp ⟨q, hq⟩

/-- A further coordinate is added. -/
theorem extend_cons {q : ℕ} {L : Fin q → ℕ} (hL : Injective L) {p : ℕ} (hp : ∀ i, L i ≠ p) (a : ℝ)
    (w : Fin q → ℝ) :
    extend (Fin.cons p L : Fin (q + 1) → ℕ) (Fin.cons a w) (0 : ℕ → ℝ) =
      Pi.single p a + extend L w 0 := by
  have hinj : Injective (Fin.cons p L : Fin (q + 1) → ℕ) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hp i hi, hL⟩
  funext p'
  by_cases h : ∃ i, (Fin.cons p L : Fin (q + 1) → ℕ) i = p'
  · obtain ⟨i, rfl⟩ := h
    rw [hinj.extend_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Pi.add_apply, Fin.cons_zero, Fin.cons_zero, Pi.single_eq_same, extend_apply']
      · simp
      · exact fun ⟨i, hi⟩ => hp i hi
    · rw [Pi.add_apply, Fin.cons_succ, Fin.cons_succ, Pi.single_eq_of_ne (hp i), hL.extend_apply,
        zero_add]
  · rw [extend_apply' _ _ _ h, Pi.add_apply, Pi.single_eq_of_ne, extend_apply']
    · simp
    · exact fun ⟨i, hi⟩ => h ⟨i.succ, by rw [Fin.cons_succ, hi]⟩
    · exact fun h' => h ⟨0, by rw [Fin.cons_zero, h']⟩

/-- The radial coordinate and the coordinates of the link of a strand. -/
theorem single_add_linkEmb_strand (a : ℝ) (w : Fin 3 → ℝ) :
    (Pi.single 1 a + linkEmb 3 1 (extendZero 3 w) : ℕ → ℝ) =
      extend ![1, 2, 3, 4] ![a, w 0, w 1, w 2] 0 := by
  rw [linkEmb_extendZero_eq_extend (by norm_num)]
  have h : (fun p : Fin 3 => linkCoord 3 1 p) = ![2, 3, 4] := by
    funext p
    fin_cases p <;> rfl
  rw [h, ← extend_cons (by decide) (by decide)]
  congr 1
  funext p
  fin_cases p <;> rfl

/-- The radial coordinate and the coordinates of the link of a bead. -/
theorem single_add_linkEmb_bead (a : ℝ) (w : Fin 6 → ℝ) :
    (Pi.single 0 a + linkEmb 3 2 (extendZero 6 w) : ℕ → ℝ) =
      extend (Fin.val : Fin 7 → ℕ) ![a, w 0, w 1, w 2, w 3, w 4, w 5] 0 := by
  rw [linkEmb_extendZero_eq_extend (by norm_num)]
  have h : (fun p : Fin 6 => linkCoord 3 2 p) = ![1, 2, 3, 4, 5, 6] := by
    funext p
    fin_cases p <;> rfl
  rw [h, ← extend_cons (by decide) (by decide)]
  congr 1
  · funext p
    fin_cases p <;> rfl
  · funext p
    fin_cases p <;> rfl

/-! ### Near the strands -/

/-- Near a strand the regular part is the product with the disc. -/
theorem mem_levelProduct_cap_iff {G : Set (StratumGraph 3 2 V l)} (hG : ∀ z ∈ G, z.1.1.1 1 = 0)
    {z : FramedGraph l} (h0 : 0 ≤ z.1.1.1 1) (h1 : z.1.1.1 1 < 1) :
    z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame G ↔
      z ∈ strandComplement ((strandDatum s t).toShape.coneGraph 1 0 G) := by
  have hL : Injective (![1, 2, 3, 4] : Fin 4 → ℕ) := by decide
  constructor
  · rintro ⟨zS, hS, v, u, hv, hu, e1, e2, e3⟩
    have hz : z.1.1.1 1 = v 0 := by
      rw [e1]
      show zS.1.1.1 1 + extend ![1, 2, 3, 4] v 0 ((![1, 2, 3, 4] : Fin 4 → ℕ) 0) = v 0
      rw [hG zS hS, hL.extend_apply, zero_add]
    rw [hz] at h0 h1
    have hr : coneRise (v 0) = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, h1.le⟩)
    obtain ⟨hv1, hv2⟩ := (capEquation_eq_zero_iff v).1 hv
    rw [fderiv_capEquation, hr] at hu
    have hu1 : u 1 = 0 := congrFun hu 0
    have hu2 : 2 * (0 * deriv coneRise (v 0) * u 0 + v 2 * u 2 + v 3 * u 3) = 0 := congrFun hu 1
    obtain ⟨τ, hτ, hbox⟩ := exists_time_strand
    refine ⟨zS, hS, ((((extendZero 3 ![1, v 2, v 3], (τ, ExtSimplex.vertex 0)),
        (extendZero 3 ![0, u 2, u 3], ![0, u 0, zS.2.snd 0])),
        ⟨WithTopology.toTopology ⊥ PUnit.unit,
          !₂[u 2 + u 0 * v 2, u 3 + u 0 * v 3, zS.2.snd 0]⟩) : StratumGraph 3 0 PUnit 0),
      (mem_strandDatum_strand s t zS.2.proj.ofTopology _).2 ⟨hbox, hτ, ![v 2, v 3], ![u 2, u 3],
        u 0, zS.2.snd 0, ?_, ?_, rfl, rfl, rfl⟩, v 0, u 0, h0, ?_, ?_, ?_, ?_⟩
    · show v 2 ^ 2 + v 3 ^ 2 = 1
      rw [hr] at hv2
      linarith
    · show v 2 * u 2 + v 3 * u 3 = 0
      linarith
    · refine e1.trans (Prod.ext ?_ rfl)
      show zS.1.1.1 + extend ![1, 2, 3, 4] v 0 =
        Pi.single 1 (v 0) + linkEmb 3 1 (extendZero 3 ![1, v 2, v 3]) + zS.1.1.1
      rw [single_add_linkEmb_strand, add_comm]
      refine congrArg (fun x : Fin 4 → ℝ => extend ![1, 2, 3, 4] x 0 + zS.1.1.1)
        (funext fun p => ?_)
      fin_cases p <;> first | rfl | exact hv1
    · refine e2.trans (Prod.ext ?_ rfl)
      show zS.1.2.1 + extend ![1, 2, 3, 4] u 0 =
        Pi.single 1 (u 0) + linkEmb 3 1 (extendZero 3 ![0, u 2, u 3]) + zS.1.2.1
      rw [single_add_linkEmb_strand, add_comm]
      refine congrArg (fun x : Fin 4 → ℝ => extend ![1, 2, 3, 4] x 0 + zS.1.2.1)
        (funext fun p => ?_)
      fin_cases p <;> first | rfl | exact hu1
    · funext d
      fin_cases d <;> rfl
    · rw [e3]
      rfl
  · rintro ⟨(zS : StratumGraph 3 2 V l), hS, zE, hE, a, b, ha, e1, e2, e3, e4⟩
    obtain ⟨-, -, e, w, b', c, he, hw, f1, f2, f3⟩ :=
      (mem_strandDatum_strand s t zS.2.proj.ofTopology zE).1 hE
    have e1' : z.1.1 = (zS.1.1.1 + extend ![1, 2, 3, 4] ![a, 1, e 0, e 1] 0, zS.1.1.2) := by
      refine e1.trans (Prod.ext ?_ rfl)
      show Pi.single 1 a + linkEmb 3 1 zE.1.1.1 + zS.1.1.1 = _
      rw [f1, single_add_linkEmb_strand, add_comm]
      rfl
    have hz : z.1.1.1 1 = a := by
      rw [e1']
      show zS.1.1.1 1 + extend ![1, 2, 3, 4] ![a, 1, e 0, e 1] 0 ((![1, 2, 3, 4] : Fin 4 → ℕ) 0) = a
      rw [hG zS hS, hL.extend_apply, zero_add]
      rfl
    have hr : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [f2] at e3
    have hb : b' = b := congrFun e3 1
    have hc : c = zS.2.snd 0 := congrFun e3 2
    refine ⟨zS, hS, ![a, 1, e 0, e 1], ![b, 0, w 0, w 1], ?_, ?_, e1', ?_, ?_⟩
    · exact (capEquation_eq_zero_iff _).2 ⟨rfl, by simp [hr, he]⟩
    · rw [fderiv_capEquation]
      funext p
      fin_cases p
      · rfl
      · simp [hr, hw]
    · refine e2.trans (Prod.ext ?_ rfl)
      show Pi.single 1 b + linkEmb 3 1 zE.1.2.1 + zS.1.2.1 = _
      rw [f2, single_add_linkEmb_strand, add_comm]
      rfl
    · have e4' := e4.trans f3
      rw [hb, hc] at e4'
      exact congrArg (fun y : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial
        (WithDiscreteTopology PUnit) (EuclideanSpace ℝ (Fin 3))) => (⟨PUnit.unit, y.snd⟩ :
          Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit _))) e4'

/-! ### Near the beads -/

/-- A time in the box of the link of a bead. -/
theorem exists_time_bead : ∃ τ : Fin 3 → ℝ, τ 0 = 1 / 2 ∧ τ 1 = 1 / 2 ∧
    ((τ, ExtSimplex.vertex 0) : (Fin 3 → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals 3 2) := by
  refine ⟨![1 / 2, 1 / 2, 7 / 8], rfl, rfl, fun d => ?_⟩
  fin_cases d
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩

/-- Near a bead and outside the tubes of the strands the regular part is the product with the
ball. -/
theorem mem_levelProduct_ball_iff_of_nonneg {G : Set (StratumGraph 3 3 E l)}
    (hG : ∀ z ∈ G, ∀ p < 7, z.1.1.1 p = 0) {z : FramedGraph l} (h0 : 0 ≤ z.1.1.1 0)
    (h1 : z.1.1.1 0 < 1) (h2 : 0 ≤ z.1.1.1 1) :
    z ∈ levelProduct Fin.val ballEquation ballFrame G ↔
      z ∈ strandComplement ((strandDatum s t).toShape.coneGraph 2 0 G) := by
  have hL : Injective (Fin.val : Fin 7 → ℕ) := Fin.val_injective
  constructor
  · rintro ⟨zS, hS, v, u, hv, hu, e1, e2, e3⟩
    have hz : ∀ p : Fin 7, z.1.1.1 p = v p := fun p => by
      rw [e1]
      show zS.1.1.1 p + extend Fin.val v 0 (p : ℕ) = v p
      rw [hG zS hS p p.2, hL.extend_apply, zero_add]
    have hz0 : z.1.1.1 0 = v 0 := hz 0
    have hz1 : z.1.1.1 1 = v 1 := hz 1
    rw [hz0] at h0 h1
    rw [hz1] at h2
    have hr : coneRise (v 0) = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, h1.le⟩)
    have hl : lowerRise (v 1) = 0 := lowerRise_eq_zero (by linarith)
    have hup : upperRise (v 1) = coneRise (v 1) := upperRise_eq_coneRise (by linarith)
    have hd := coneRise_mul_deriv (v 1)
    rw [hl, zero_mul, add_zero] at hd
    obtain ⟨hv2, hv5, hv3, hv6⟩ := (ballEquation_eq_zero_iff v).1 hv
    rw [hl] at hv3
    rw [hr, hup] at hv6
    rw [fderiv_ballEquation, hr, hl, ← hd] at hu
    have hu2 : u 2 = 0 := congrFun hu 0
    have hu5 : u 5 = 0 := congrFun hu 1
    have hu3 : 2 * (0 * deriv lowerRise (v 1) * u 1 + v 3 * u 3 + v 4 * u 4) = 0 := congrFun hu 2
    have hu6 : 2 * (0 * deriv coneRise (v 0) * u 0 + coneRise (v 1) * deriv coneRise (v 1) * u 1 +
      v 6 * u 6) = 0 := congrFun hu 3
    obtain ⟨τ, hτ0, hτ1, hbox⟩ := exists_time_bead
    refine ⟨zS, hS, ((((extendZero 6 ![v 1, 1, v 3, v 4, 0, v 6], (τ, ExtSimplex.vertex 0)),
        (extendZero 6 ![u 1, 0, u 3, u 4, 0, u 6], ![0, 0, u 0])),
        ⟨WithTopology.toTopology ⊥ PUnit.unit,
          !₂[u 3 + (u 1 + coneRise (v 1) * u 0) * v 3, u 4 + (u 1 + coneRise (v 1) * u 0) * v 4,
            u 6 + v 6 * u 0]⟩) : StratumGraph 3 0 PUnit 0),
      (mem_strandDatum_bead s t zS.2.proj.ofTopology _).2 ⟨hbox, hτ0, hτ1, ![v 3, v 4],
        ![u 3, u 4], v 1, v 6, u 1, u 6, u 0, ?_, ?_, h2, ?_, ?_, rfl, rfl, rfl⟩, v 0, u 0, h0, ?_,
      ?_, ?_, ?_⟩
    · show v 3 ^ 2 + v 4 ^ 2 = 1
      linarith
    · show v 3 * u 3 + v 4 * u 4 = 0
      linarith
    · linarith
    · linarith
    · refine e1.trans (Prod.ext ?_ rfl)
      show zS.1.1.1 + extend Fin.val v 0 =
        Pi.single 0 (v 0) + linkEmb 3 2 (extendZero 6 ![v 1, 1, v 3, v 4, 0, v 6]) + zS.1.1.1
      rw [single_add_linkEmb_bead, add_comm]
      refine congrArg (fun x : Fin 7 → ℝ => extend Fin.val x 0 + zS.1.1.1) (funext fun p => ?_)
      fin_cases p <;> first | rfl | exact hv2 | exact hv5
    · refine e2.trans (Prod.ext ?_ rfl)
      show zS.1.2.1 + extend Fin.val u 0 =
        Pi.single 0 (u 0) + linkEmb 3 2 (extendZero 6 ![u 1, 0, u 3, u 4, 0, u 6]) + zS.1.2.1
      rw [single_add_linkEmb_bead, add_comm]
      refine congrArg (fun x : Fin 7 → ℝ => extend Fin.val x 0 + zS.1.2.1) (funext fun p => ?_)
      fin_cases p <;> first | rfl | exact hu2 | exact hu5
    · funext d
      fin_cases d <;> rfl
    · rw [e3, ← hup]
      rfl
  · rintro ⟨(zS : StratumGraph 3 3 E l), hS, zE, hE, a, b, ha, e1, e2, e3, e4⟩
    obtain ⟨-, -, -, e, w, r, x, r', x', c, he, hw, hr, hrx, hd, f1, f2, f3⟩ :=
      (mem_strandDatum_bead s t zS.2.proj.ofTopology zE).1 hE
    have e1' : z.1.1 =
        (zS.1.1.1 + extend Fin.val ![a, r, 1, e 0, e 1, 0, x] 0, zS.1.1.2) := by
      refine e1.trans (Prod.ext ?_ rfl)
      show Pi.single 0 a + linkEmb 3 2 zE.1.1.1 + zS.1.1.1 = _
      rw [f1, single_add_linkEmb_bead, add_comm]
      rfl
    have hz : z.1.1.1 0 = a := by
      rw [e1']
      show zS.1.1.1 0 + extend Fin.val ![a, r, 1, e 0, e 1, 0, x] 0 ((0 : Fin 7) : ℕ) = a
      rw [hG zS hS 0 (by norm_num), hL.extend_apply, zero_add]
      rfl
    have hr0 : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)
    have hl : lowerRise r = 0 := lowerRise_eq_zero (by linarith)
    have hup : upperRise r = coneRise r := upperRise_eq_coneRise (by linarith)
    have hdr := coneRise_mul_deriv r
    rw [hl, zero_mul, add_zero] at hdr
    rw [f2] at e3
    have hc : c = b := congrFun e3 2
    refine ⟨zS, hS, ![a, r, 1, e 0, e 1, 0, x], ![b, r', 0, w 0, w 1, 0, x'], ?_, ?_, e1', ?_, ?_⟩
    · exact (ballEquation_eq_zero_iff _).2 ⟨rfl, rfl, by simp [hl, he], by simp [hr0, hup, hrx]⟩
    · rw [fderiv_ballEquation]
      funext p
      fin_cases p
      · rfl
      · rfl
      · simp [hl, hw]
      · show 2 * (coneRise a * deriv coneRise a * b + upperRise r * deriv upperRise r * r' +
          x * x') = 0
        rw [hr0, ← hdr]
        linarith
    · refine e2.trans (Prod.ext ?_ rfl)
      show Pi.single 0 b + linkEmb 3 2 zE.1.2.1 + zS.1.2.1 = _
      rw [f2, single_add_linkEmb_bead, add_comm]
      rfl
    · have e4' := e4.trans f3
      rw [hc, ← hup] at e4'
      exact congrArg (fun y : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial
        (WithDiscreteTopology PUnit) (EuclideanSpace ℝ (Fin 3))) => (⟨PUnit.unit, y.snd⟩ :
          Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit _))) e4'

/-- The coordinates of the ball with those of the disc at a singular point of the link. -/
theorem extend_ball_eq_add (a x : ℝ) (v : Fin 4 → ℝ) :
    extend (Fin.val : Fin 7 → ℕ) ![a, v 0, v 1, v 2, v 3, 0, x] (0 : ℕ → ℝ) =
      extend (Fin.val : Fin 7 → ℕ) ![a, 0, 0, 0, 0, 0, x] 0 + extend ![1, 2, 3, 4] v 0 := by
  have hL : Injective (![1, 2, 3, 4] : Fin 4 → ℕ) := by decide
  funext p
  rw [Pi.add_apply]
  by_cases hp : p < 7
  · have e := fun w : Fin 7 → ℝ => Fin.val_injective.extend_apply w (0 : ℕ → ℝ) ⟨p, hp⟩
    have e' := fun i : Fin 4 => ((zero_add _).trans (hL.extend_apply v (0 : ℕ → ℝ) i)).symm
    dsimp only at e
    rw [e, e]
    interval_cases p
    · rw [extend_apply' _ _ _ (by decide)]
      exact (add_zero a).symm
    · exact e' 0
    · exact e' 1
    · exact e' 2
    · exact e' 3
    · rw [extend_apply' _ _ _ (by decide)]
      exact (add_zero 0).symm
    · rw [extend_apply' _ _ _ (by decide)]
      exact (add_zero x).symm
  · have h7 : ¬ ∃ i : Fin 7, (i : ℕ) = p := fun ⟨i, hi⟩ => hp (hi ▸ i.2)
    rw [extend_apply' _ _ _ h7, extend_apply' _ _ _ h7, extend_apply', Pi.zero_apply, add_zero]
    rintro ⟨i, rfl⟩
    fin_cases i <;> exact hp (by norm_num)

/-- The strands near a bead: the sums of the bead with a radial coordinate and one of the two
heights. -/
theorem mem_coneGraph_poles_iff {G : Set (StratumGraph 3 3 E l)} (y : StratumGraph 3 2 V l) :
    y ∈ (strandDatum s t).toShape.coneGraph 2 2 G ↔ ∃ z ∈ G, ∃ a x b : ℝ, 0 ≤ a ∧ x ^ 2 = 1 ∧
      y.1.1 = (z.1.1.1 + extend (Fin.val : Fin 7 → ℕ) ![a, 0, 0, 0, 0, 0, x] 0, z.1.1.2) ∧
      y.1.2 = (z.1.2.1 + extend (Fin.val : Fin 7 → ℕ) ![b, 0, 0, 0, 0, 0, 0] 0, z.1.2.2) ∧
      y.2 = ⟨WithTopology.toTopology ⊥ (if x < 0 then s z.2.proj.ofTopology else
        t z.2.proj.ofTopology), !₂[x * b]⟩ := by
  have h0 : linkEmb 3 2 0 = linkEmb 3 2 (extendZero 6 0) :=
    congrArg (linkEmb 3 2) (funext fun p => by simp [extendZero])
  constructor
  · rintro ⟨(z : StratumGraph 3 3 E l), hz, zE, hE, a, b, ha, f1, f2, f3, f4⟩
    obtain ⟨-, -, -, x, c, hx, g1, g2, g3⟩ :=
      (mem_strandDatum_poles s t z.2.proj.ofTopology zE).1 hE
    rw [g2] at f3
    obtain rfl : c = b := congrFun f3 2
    refine ⟨z, hz, a, x, c, ha, hx, f1.trans (Prod.ext ?_ rfl), f2.trans (Prod.ext ?_ rfl),
      f4.trans g3⟩
    · show Pi.single 0 a + linkEmb 3 2 zE.1.1.1 + z.1.1.1 = _
      rw [g1, single_add_linkEmb_bead, add_comm]
      rfl
    · show Pi.single 0 c + linkEmb 3 2 zE.1.2.1 + z.1.2.1 = _
      rw [g2]
      show Pi.single 0 c + linkEmb 3 2 0 + z.1.2.1 = _
      rw [h0, single_add_linkEmb_bead, add_comm]
      rfl
  · rintro ⟨z, hz, a, x, b, ha, hx, e1, e2, e3⟩
    obtain ⟨τ, hτ0, hτ1, hbox⟩ := exists_time_bead
    refine ⟨z, hz, ((((extendZero 6 ![0, 0, 0, 0, 0, x], (τ, ExtSimplex.vertex 0)),
      (0, ![0, 0, b])), ⟨WithTopology.toTopology ⊥ (if x < 0 then s z.2.proj.ofTopology else
        t z.2.proj.ofTopology), !₂[x * b]⟩) : StratumGraph 3 2 V 0),
      (mem_strandDatum_poles s t z.2.proj.ofTopology _).2 ⟨hbox, hτ0, hτ1, x, b, hx, rfl, rfl, rfl⟩,
      a, b, ha, e1.trans (Prod.ext ?_ rfl), e2.trans (Prod.ext ?_ rfl), ?_, e3⟩
    · show _ = Pi.single 0 a + linkEmb 3 2 (extendZero 6 ![0, 0, 0, 0, 0, x]) + z.1.1.1
      rw [single_add_linkEmb_bead, add_comm]
      rfl
    · show _ = Pi.single 0 b + linkEmb 3 2 0 + z.1.2.1
      rw [h0, single_add_linkEmb_bead, add_comm]
      rfl
    · funext d
      fin_cases d <;> rfl

/-- Near a bead and inside the tubes of the strands the filled strands are the product with the
ball. -/
theorem mem_levelProduct_ball_iff_of_nonpos {G : Set (StratumGraph 3 3 E l)}
    (hG : ∀ z ∈ G, ∀ p < 7, z.1.1.1 p = 0) {z : FramedGraph l} (h0 : 0 ≤ z.1.1.1 0)
    (h1 : z.1.1.1 0 < 1) (h2 : z.1.1.1 1 ≤ 0) :
    z ∈ levelProduct Fin.val ballEquation ballFrame G ↔
      z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame
        ((strandDatum s t).toShape.coneGraph 2 2 G) := by
  have hL : Injective (Fin.val : Fin 7 → ℕ) := Fin.val_injective
  constructor
  · rintro ⟨zS, hS, v, u, hv, hu, e1, e2, e3⟩
    have hz : ∀ p : Fin 7, z.1.1.1 p = v p := fun p => by
      rw [e1]
      show zS.1.1.1 p + extend Fin.val v 0 (p : ℕ) = v p
      rw [hG zS hS p p.2, hL.extend_apply, zero_add]
    have hz0 : z.1.1.1 0 = v 0 := hz 0
    have hz1 : z.1.1.1 1 = v 1 := hz 1
    rw [hz0] at h0 h1
    rw [hz1] at h2
    have hr : coneRise (v 0) = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, h1.le⟩)
    have hup : upperRise (v 1) = 0 := upperRise_eq_zero (by linarith)
    have hl : lowerRise (v 1) = coneRise (v 1) := lowerRise_eq_coneRise (by linarith)
    have hd := coneRise_mul_deriv (v 1)
    rw [hup, zero_mul, zero_add] at hd
    obtain ⟨hv2, hv5, hv3, hv6⟩ := (ballEquation_eq_zero_iff v).1 hv
    rw [hl] at hv3
    rw [hr, hup] at hv6
    rw [fderiv_ballEquation, hr, hup, ← hd] at hu
    have hu2 : u 2 = 0 := congrFun hu 0
    have hu5 : u 5 = 0 := congrFun hu 1
    have hu3 : 2 * (coneRise (v 1) * deriv coneRise (v 1) * u 1 + v 3 * u 3 + v 4 * u 4) = 0 :=
      congrFun hu 2
    have hu6 : 2 * (0 * deriv coneRise (v 0) * u 0 + 0 * deriv upperRise (v 1) * u 1 +
      v 6 * u 6) = 0 := congrFun hu 3
    have hx : v 6 ^ 2 = 1 := by linarith
    have hx6 : u 6 = 0 := by
      have : v 6 * (v 6 * u 6) = 0 := by rw [show v 6 * u 6 = 0 by linarith, mul_zero]
      rwa [← mul_assoc, ← sq, hx, one_mul] at this
    refine ⟨_, (mem_coneGraph_poles_iff s t (((_, _), ⟨_, _⟩) : StratumGraph 3 2 V l)).2
      ⟨zS, hS, v 0, v 6, u 0, h0, hx, rfl, rfl, rfl⟩, ![v 1, 1, v 3, v 4], ![u 1, 0, u 3, u 4],
      (capEquation_eq_zero_iff _).2 ⟨rfl, hv3⟩, ?_, e1.trans (Prod.ext ?_ rfl),
      e2.trans (Prod.ext ?_ rfl), ?_⟩
    · rw [fderiv_capEquation]
      funext p
      fin_cases p
      · rfl
      · exact hu3
    · show _ = zS.1.1.1 + extend Fin.val ![v 0, 0, 0, 0, 0, 0, v 6] 0 +
        extend ![1, 2, 3, 4] ![v 1, 1, v 3, v 4] 0
      rw [add_assoc, ← extend_ball_eq_add (v 0) (v 6) ![v 1, 1, v 3, v 4]]
      refine congrArg (fun x : Fin 7 → ℝ => zS.1.1.1 + extend Fin.val x 0) (funext fun p => ?_)
      fin_cases p <;> first | rfl | exact hv2 | exact hv5
    · show _ = zS.1.2.1 + extend Fin.val ![u 0, 0, 0, 0, 0, 0, 0] 0 +
        extend ![1, 2, 3, 4] ![u 1, 0, u 3, u 4] 0
      rw [add_assoc, ← extend_ball_eq_add (u 0) 0 ![u 1, 0, u 3, u 4]]
      refine congrArg (fun x : Fin 7 → ℝ => zS.1.2.1 + extend Fin.val x 0) (funext fun p => ?_)
      fin_cases p <;> first | rfl | exact hu2 | exact hu5 | exact hx6
    · rw [e3]
      refine congrArg (fun y : EuclideanSpace ℝ (Fin 3) => (⟨PUnit.unit, y⟩ :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit _))) ?_
      ext d
      fin_cases d
      · show u 3 + (u 1 + upperRise (v 1) * u 0) * v 3 = u 3 + u 1 * v 3
        rw [hup, zero_mul, add_zero]
      · show u 4 + (u 1 + upperRise (v 1) * u 0) * v 4 = u 4 + u 1 * v 4
        rw [hup, zero_mul, add_zero]
      · show u 6 + v 6 * u 0 = v 6 * u 0
        rw [hx6, zero_add]
  · rintro ⟨zT, hT, v, u, hv, hu, e1, e2, e3⟩
    obtain ⟨zS, hS, a, x, b, ha, hx, f1, f2, f3⟩ := (mem_coneGraph_poles_iff s t zT).1 hT
    obtain ⟨hv1, hv2⟩ := (capEquation_eq_zero_iff v).1 hv
    have e1' : z.1.1 =
        (zS.1.1.1 + extend Fin.val ![a, v 0, v 1, v 2, v 3, 0, x] 0, zS.1.1.2) := by
      rw [e1, f1, extend_ball_eq_add a x v, ← add_assoc]
    have hz : ∀ p : Fin 7, z.1.1.1 p = ![a, v 0, v 1, v 2, v 3, 0, x] p := fun p => by
      rw [e1']
      show zS.1.1.1 p + extend Fin.val ![a, v 0, v 1, v 2, v 3, 0, x] 0 (p : ℕ) = _
      rw [hG zS hS p p.2, hL.extend_apply, zero_add]
    have hz0 : z.1.1.1 0 = a := hz 0
    have hz1 : z.1.1.1 1 = v 0 := hz 1
    rw [hz0] at h1
    rw [hz1] at h2
    have hr0 : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, h1.le⟩)
    have hup : upperRise (v 0) = 0 := upperRise_eq_zero (by linarith)
    have hl : lowerRise (v 0) = coneRise (v 0) := lowerRise_eq_coneRise (by linarith)
    have hd := coneRise_mul_deriv (v 0)
    rw [hup, zero_mul, zero_add] at hd
    rw [fderiv_capEquation] at hu
    have hu1 : u 1 = 0 := congrFun hu 0
    have hu2 : 2 * (coneRise (v 0) * deriv coneRise (v 0) * u 0 + v 2 * u 2 + v 3 * u 3) = 0 :=
      congrFun hu 1
    refine ⟨zS, hS, ![a, v 0, v 1, v 2, v 3, 0, x], ![b, u 0, u 1, u 2, u 3, 0, 0], ?_, ?_, e1', ?_,
      ?_⟩
    · refine (ballEquation_eq_zero_iff _).2 ⟨hv1, rfl, ?_, ?_⟩
      · show lowerRise (v 0) ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1
        rw [hl, hv2]
      · show coneRise a ^ 2 + upperRise (v 0) ^ 2 + x ^ 2 = 1
        rw [hr0, hup, hx]
        norm_num
    · rw [fderiv_ballEquation]
      funext p
      fin_cases p
      · exact hu1
      · rfl
      · show 2 * (lowerRise (v 0) * deriv lowerRise (v 0) * u 0 + v 2 * u 2 + v 3 * u 3) = 0
        rw [← hd]
        exact hu2
      · show 2 * (coneRise a * deriv coneRise a * b +
          upperRise (v 0) * deriv upperRise (v 0) * u 0 + x * 0) = 0
        rw [hr0, hup]
        ring
    · rw [e2, f2, extend_ball_eq_add b 0 u, ← add_assoc]
    · rw [e3, f3]
      refine congrArg (fun y : EuclideanSpace ℝ (Fin 3) => (⟨PUnit.unit, y⟩ :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit _))) ?_
      ext d
      fin_cases d
      · show u 2 + u 0 * v 2 = u 2 + (u 0 + upperRise (v 0) * b) * v 2
        rw [hup, zero_mul, add_zero]
      · show u 3 + u 0 * v 3 = u 3 + (u 0 + upperRise (v 0) * b) * v 3
        rw [hup, zero_mul, add_zero]
      · show x * b = 0 + x * b
        rw [zero_add]

end CobordismSingularities
