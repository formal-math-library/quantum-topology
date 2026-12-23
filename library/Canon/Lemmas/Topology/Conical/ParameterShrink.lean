/-
Disks shrink around the centres of their charts.
-/
import Canon.Lemmas.Topology.Conical.Radial
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily
import Canon.Lemmas.Topology.Conical.Shrinking
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Disks shrink around the centres of their charts

At time `r` a basic is carried into itself by `v ↦ v / √(1 + r² |v|²)`, applied to the Euclidean
coordinate and to the radius; this is conically smooth in the time and the point, so is the inverse
on the image, and the images get into every neighbourhood of the centre.  A space covered by
finitely many charts with disjoint images therefore shrinks around their centres.

## Main definitions

* `Topology.Conical.contract σ`: the contraction, and its inverse for `σ = -1`.

## Main results

* `Topology.Conical.smoothOn_contract`: contractions are conically smooth.
* `Topology.exists_isShrinking`: finitely many disjoint charts give a shrinking.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

namespace Conical

/-- The factor `1 / √(1 + a v²)`. -/
def damp (a v : ℝ) : ℝ :=
  (Real.sqrt (1 + a * v ^ 2))⁻¹

/-- The factor is positive where it is defined. -/
theorem damp_pos {a v : ℝ} (h : 0 < 1 + a * v ^ 2) : 0 < damp a v :=
  inv_pos.2 (Real.sqrt_pos.2 h)

/-- Reversing the sign inverts: the first half. -/
theorem one_sub_damp {a v : ℝ} (h : 0 < 1 + a * v ^ 2) :
    1 + -a * (damp a v * v) ^ 2 = (1 + a * v ^ 2)⁻¹ := by
  rw [damp, mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- Reversing the sign inverts the change of lengths. -/
theorem damp_neg_mul_damp {a v : ℝ} (h : 0 < 1 + a * v ^ 2) :
    damp (-a) (damp a v * v) * damp a v = 1 := by
  rw [damp, one_sub_damp h, Real.sqrt_inv, inv_inv, damp, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne']

/-- The factor changes the sign of no length it is applied to. -/
theorem one_add_mul_neg_damp_pos {a v : ℝ} (h : 0 < 1 + a * v ^ 2) :
    0 < 1 + -a * (damp a v * v) ^ 2 := by
  rw [one_sub_damp h]
  exact inv_pos.2 h

/-- The factor depends smoothly on both arguments where it is defined. -/
theorem contDiffOn_damp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℝ}
    {V : Set F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V)
    (hV : ∀ x ∈ V, 0 < 1 + f x * g x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (Real.sqrt (1 + f x * g x))⁻¹) V :=
  ((contDiffOn_const.add (hf.mul hg)).sqrt fun x hx => (hV x hx).ne').inv
    fun x hx => (Real.sqrt_pos.2 (hV x hx)).ne'

variable {i : ℕ} {L : Type}

/-- The domain of a contraction. -/
def contractDomain (σ : ℝ) : Set ((ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L) :=
  {z | 0 < 1 + σ * z.1.1 ^ 2 * ‖z.1.2‖ ^ 2 ∧
    0 < 1 + σ * z.1.1 ^ 2 * (OpenCone.radius z.2 : ℝ) ^ 2}

/-- The contraction of a basic at a time, for `σ = 1`, and its inverse for `σ = -1`. -/
def contract (σ : ℝ) (z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L) :
    (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L :=
  ((z.1.1, damp (σ * z.1.1 ^ 2) ‖z.1.2‖ • z.1.2),
    OpenCone.scale (Real.toNNReal (damp (σ * z.1.1 ^ 2) (OpenCone.radius z.2))) z.2)

/-- A contraction keeps the time. -/
theorem contract_fst_fst (σ : ℝ) (z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L) :
    (contract σ z).1.1 = z.1.1 :=
  rfl

/-- Contracting is defined everywhere. -/
theorem contractDomain_one :
    contractDomain (i := i) (L := L) 1 = univ :=
  eq_univ_of_forall fun _ => ⟨by positivity, by positivity⟩

/-- The radius after a contraction. -/
theorem radius_contract {σ : ℝ} {z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L}
    (hz : z ∈ contractDomain σ) :
    (OpenCone.radius (contract σ z).2 : ℝ) =
      damp (σ * z.1.1 ^ 2) (OpenCone.radius z.2) * OpenCone.radius z.2 := by
  rw [contract, OpenCone.radius_scale, NNReal.coe_mul, Real.coe_toNNReal _ (damp_pos hz.2).le]

/-- The length of the Euclidean coordinate after a contraction. -/
theorem norm_contract {σ : ℝ} {z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L}
    (hz : z ∈ contractDomain σ) :
    ‖(contract σ z).1.2‖ = damp (σ * z.1.1 ^ 2) ‖z.1.2‖ * ‖z.1.2‖ := by
  rw [contract, norm_smul, Real.norm_eq_abs, abs_of_pos (damp_pos hz.1)]

/-- Contractions take their domain into the opposite one. -/
theorem contract_mem {σ : ℝ} {z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L}
    (hz : z ∈ contractDomain σ) : contract σ z ∈ contractDomain (-σ) := by
  constructor
  · rw [contract_fst_fst, norm_contract hz, neg_mul]
    exact one_add_mul_neg_damp_pos hz.1
  · rw [contract_fst_fst, radius_contract hz, neg_mul]
    exact one_add_mul_neg_damp_pos hz.2

/-- The opposite contraction inverts a contraction. -/
theorem contract_neg_contract {σ : ℝ} {z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L}
    (hz : z ∈ contractDomain σ) : contract (-σ) (contract σ z) = z := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · show damp (-σ * z.1.1 ^ 2) ‖(contract σ z).1.2‖ • (contract σ z).1.2 = z.1.2
    rw [norm_contract hz, neg_mul, contract, smul_smul, damp_neg_mul_damp hz.1, one_smul]
  · show OpenCone.scale (Real.toNNReal
      (damp (-σ * z.1.1 ^ 2) (OpenCone.radius (contract σ z).2))) (contract σ z).2 = z.2
    rw [radius_contract hz, neg_mul, contract, OpenCone.scale_scale,
      ← Real.toNNReal_mul (damp_pos (one_add_mul_neg_damp_pos hz.2)).le, damp_neg_mul_damp hz.2,
      Real.toNNReal_one, OpenCone.scale_one]

/-- At time zero nothing moves. -/
theorem contract_zero (σ : ℝ) (p : EuclideanSpace ℝ (Fin i)) (c : OpenCone L) :
    contract σ ((0, p), c) = ((0, p), c) := by
  simp [contract, damp]

/-- The centre stays. -/
theorem contract_centre (σ r : ℝ) :
    contract σ ((r, (0 : EuclideanSpace ℝ (Fin i))), (OpenCone.apex : OpenCone L)) =
      ((r, 0), OpenCone.apex) := by
  simp [contract]

/-- Contracting at time `r` leaves lengths at most `1 / |r|`. -/
theorem damp_mul_le {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) : damp (r ^ 2) v * v ≤ r⁻¹ := by
  have h : 0 < 1 + r ^ 2 * v ^ 2 := by positivity
  rw [damp, inv_mul_le_iff₀ (Real.sqrt_pos.2 h), ← div_eq_mul_inv, le_div_iff₀ hr]
  refine (le_of_eq (Real.sqrt_sq (mul_nonneg hv hr.le)).symm).trans (Real.sqrt_le_sqrt ?_)
  nlinarith

variable [TopologicalSpace L] [CompactSpace L]

omit [CompactSpace L] in
/-- The domain of a contraction is open. -/
theorem isOpen_contractDomain (σ : ℝ) : IsOpen (contractDomain (i := i) (L := L) σ) := by
  have hr : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone L =>
      (OpenCone.radius z.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (continuous_const.add
      ((continuous_const.mul (continuous_fst.fst.pow 2)).mul (continuous_fst.snd.norm.pow 2)))
  · exact isOpen_lt continuous_const (continuous_const.add
      ((continuous_const.mul (continuous_fst.fst.pow 2)).mul (hr.pow 2)))

omit [TopologicalSpace L] [CompactSpace L] in
/-- The change of the Euclidean coordinate is smooth. -/
theorem contDiffOn_contract_base (σ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ × EuclideanSpace ℝ (Fin i) =>
      (y.1, damp (σ * y.1 ^ 2) ‖y.2‖ • y.2)) {y | 0 < 1 + σ * y.1 ^ 2 * ‖y.2‖ ^ 2} := by
  refine contDiffOn_fst.prodMk (ContDiffOn.smul
    (f := fun y : ℝ × EuclideanSpace ℝ (Fin i) => damp (σ * y.1 ^ 2) ‖y.2‖) (g := Prod.snd) ?_
    contDiffOn_snd)
  exact contDiffOn_damp (contDiffOn_const.mul (contDiffOn_fst.pow 2))
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn fun y hy => hy

/-- Contractions are conically smooth. -/
theorem smoothOn_contract {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] (σ : ℝ) :
    conicallySmoothLevel.SmoothOn a a (ℝ × EuclideanSpace ℝ (Fin i))
      (ℝ × EuclideanSpace ℝ (Fin i)) (contractDomain σ) (contract σ) := by
  let S : Set ((ℝ × EuclideanSpace ℝ (Fin i)) × ℝ≥0) :=
    {y | 0 < 1 + σ * y.1.1 ^ 2 * (y.2 : ℝ) ^ 2}
  let q : (ℝ × EuclideanSpace ℝ (Fin i)) × ℝ≥0 → ℝ≥0 :=
    fun y => Real.toNNReal (damp (σ * y.1.1 ^ 2) y.2)
  have hc : Continuous fun y : (ℝ × EuclideanSpace ℝ (Fin i)) × ℝ≥0 =>
      1 + σ * y.1.1 ^ 2 * (y.2 : ℝ) ^ 2 :=
    continuous_const.add ((continuous_const.mul (continuous_fst.fst.pow 2)).mul
      ((NNReal.continuous_coe.comp continuous_snd).pow 2))
  have hq : ContinuousOn q S := continuous_real_toNNReal.comp_continuousOn
    ((Real.continuous_sqrt.comp hc).continuousOn.inv₀ fun y hy => (Real.sqrt_pos.2 hy).ne')
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × EuclideanSpace ℝ (Fin i)) × ℝ =>
      Real.log ((q (p.1, Real.toNNReal (Real.exp p.2)) : ℝ) * Real.exp p.2))
      {p | (p.1, Real.toNNReal (Real.exp p.2)) ∈ S} := by
    have hmem : ∀ p ∈ {p : (ℝ × EuclideanSpace ℝ (Fin i)) × ℝ |
        (p.1, Real.toNNReal (Real.exp p.2)) ∈ S},
        0 < 1 + σ * p.1.1 ^ 2 * Real.exp p.2 ^ 2 := fun p hp => by
      have h : 0 < 1 + σ * p.1.1 ^ 2 * ((Real.toNNReal (Real.exp p.2) : ℝ≥0) : ℝ) ^ 2 := hp
      rwa [Real.coe_toNNReal _ (Real.exp_pos _).le] at h
    refine ContDiffOn.congr (f := fun p =>
      Real.log (damp (σ * p.1.1 ^ 2) (Real.exp p.2) * Real.exp p.2)) ?_ fun p hp => ?_
    · refine ContDiffOn.log ((contDiffOn_damp (contDiffOn_const.mul (contDiffOn_fst.fst.pow 2))
        ((Real.contDiff_exp.comp contDiff_snd).pow 2).contDiffOn hmem).mul
          (Real.contDiff_exp.comp contDiff_snd).contDiffOn) fun p hp =>
            (mul_pos (damp_pos (hmem p hp)) (Real.exp_pos _)).ne'
    · simp only [q, Real.coe_toNNReal _ (Real.exp_pos p.2).le,
        Real.coe_toNNReal _ (damp_pos (hmem p hp)).le]
  have h₁ := smoothOn_radialFamily a (U := contractDomain σ) (isOpen_lt continuous_const hc) hq
    (fun y hy _ => (Real.toNNReal_pos.2 (damp_pos hy)).ne') hd fun z hz => hz.2
  have h₂ := smoothOn_base a (U := {z : (ℝ × EuclideanSpace ℝ (Fin i)) × OpenCone X.carrier |
      0 < 1 + σ * z.1.1 ^ 2 * ‖z.1.2‖ ^ 2}) (isOpen_lt continuous_const
        (show Continuous fun y : ℝ × EuclideanSpace ℝ (Fin i) => 1 + σ * y.1 ^ 2 * ‖y.2‖ ^ 2 from
          continuous_const.add ((continuous_const.mul (continuous_fst.pow 2)).mul
            (continuous_snd.norm.pow 2))))
    (contDiffOn_contract_base (i := i) σ) fun z hz => hz
  exact (h₂.comp h₁ fun z hz => hz.1).congr fun z _ => rfl

end Conical

variable {X Y : ConicallySmoothStratifiedSpace} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A family given in charts through every point by conically smooth maps is conically smooth. -/
theorem isConicallySmoothFamilyOn_of_charts {S : Set (E × X.carrier)}
    {f : E × X.carrier → Y.carrier}
    (h : ∀ z ∈ S, ∃ φ ∈ X.charts, ∃ ψ ∈ Y.charts,
      ∃ (V : Set ((E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier))
        (c : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier),
        z.2 ∈ range φ.map ∧
        conicallySmoothLevel.SmoothOn φ.str ψ.str (E × EuclideanSpace ℝ (Fin φ.dim))
          (EuclideanSpace ℝ (Fin ψ.dim)) V c ∧
        ∀ y, φ.prodMap E y ∈ S → y ∈ V ∧ f (φ.prodMap E y) = ψ.map (c y)) :
    IsConicallySmoothFamilyOn E S f := by
  refine IsConicallySmoothFamilyOn.of_local fun z hz => ?_
  obtain ⟨φ, hφ, ψ, hψ, V, c, hzφ, hc, hval⟩ := h z hz
  refine ⟨univ ×ˢ range φ.map, isOpen_univ.prod (X.str.isOpenEmbedding_map hφ).isOpen_range,
    ⟨trivial, hzφ⟩, fun χ hχ χ' hχ' g hg => ?_⟩
  have := X.str.compactSpace_link hχ
  have := X.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin χ'.dim) × OpenCone χ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let P := χ.prodMap E ⁻¹' (S ∩ univ ×ˢ range φ.map ∩ f ⁻¹' range χ'.map)
  have h₀ := Conical.smoothOn_base χ.str (U := P)
    (u := fun q : E × EuclideanSpace ℝ (Fin χ.dim) => q.2) isOpen_univ
    contDiff_snd.contDiffOn (mapsTo_univ _ _)
  have h₁ := ((smoothOn_transition X.str hχ hφ (Function.invFun φ.map ∘ χ.map)
    (χ.map ⁻¹' range φ.map) fun y hy => Function.invFun_eq hy).comp h₀
      fun y hy => hy.1.2.2).pair (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin χ.dim)))
  let l : (E × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier →
      (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier := fun y =>
    ((y.1.1, (Function.invFun φ.map (χ.map (y.1.2, y.2))).1),
      (Function.invFun φ.map (χ.map (y.1.2, y.2))).2)
  have hl : ∀ y ∈ P, φ.prodMap E (l y) = χ.prodMap E y := fun y hy =>
    Prod.ext rfl (Function.invFun_eq hy.1.2.2)
  have hin : ∀ y ∈ P, l y ∈ V ∧ f (χ.prodMap E y) = ψ.map (c (l y)) := fun y hy => by
    have := hval (l y) (by rw [hl y hy]; exact hy.1.1)
    rwa [hl y hy] at this
  have h₂ := smoothOn_transition Y.str hψ hχ' (Function.invFun χ'.map ∘ ψ.map)
    (ψ.map ⁻¹' range χ'.map) fun y hy => Function.invFun_eq hy
  have hmaps : ∀ y ∈ P, ψ.map (c (l y)) ∈ range χ'.map := fun y hy =>
    (hin y hy).2 ▸ hy.2
  refine (h₂.comp (hc.comp h₁ fun y hy => (hin y hy).1) hmaps).congr fun y hy =>
    (Y.str.isOpenEmbedding_map hχ').injective ((hg hy).trans ?_)
  exact (hin y hy).2.trans (Function.invFun_eq (hmaps y hy)).symm

/-- **A space covered by finitely many charts with disjoint images shrinks around their
centres.** -/
theorem exists_isShrinking {ι : Type} [Finite ι]
    (φ : ι → BasicChart ConicallySmoothStructure X.toStratifiedSpace) (hφ : ∀ j, φ j ∈ X.charts)
    (hdisj : Pairwise fun j j' => Disjoint (range (φ j).map) (range (φ j').map))
    (hcov : ∀ x, ∃ j, x ∈ range (φ j).map) :
    ∃ s, IsShrinking X (range fun j => (φ j).map (0, OpenCone.apex)) s := by
  classical
  choose idx hidx using hcov
  have : ∀ j, CompactSpace (φ j).link.carrier := fun j => X.str.compactSpace_link (hφ j)
  have : ∀ j, Nonempty (EuclideanSpace ℝ (Fin (φ j).dim) × OpenCone (φ j).link.carrier) :=
    fun j => ⟨(0, OpenCone.apex)⟩
  have hemb : ∀ j, IsOpenEmbedding (φ j).map := fun j => X.str.isOpenEmbedding_map (hφ j)
  have huniq : ∀ {j x}, x ∈ range (φ j).map → idx x = j := fun {j x} hx => by
    by_contra h
    exact Set.disjoint_left.1 (hdisj h) (hidx x) hx
  let drop : ∀ j, (ℝ × EuclideanSpace ℝ (Fin (φ j).dim)) × OpenCone (φ j).link.carrier →
      EuclideanSpace ℝ (Fin (φ j).dim) × OpenCone (φ j).link.carrier := fun j y => (y.1.2, y.2)
  let move : ∀ j, ℝ → (ℝ × EuclideanSpace ℝ (Fin (φ j).dim)) × OpenCone (φ j).link.carrier →
      X.carrier := fun j σ y => (φ j).map (drop j (Conical.contract σ y))
  let moveAt : ι → ℝ × X.carrier → X.carrier := fun j z =>
    move j 1 ((z.1, (Function.invFun (φ j).map z.2).1), (Function.invFun (φ j).map z.2).2)
  let s : ℝ × X.carrier → X.carrier := fun z => moveAt (idx z.2) z
  have hs : ∀ j y, s ((φ j).prodMap ℝ y) = move j 1 y := fun j y => by
    have hi : idx ((φ j).prodMap ℝ y).2 = j := huniq ⟨_, rfl⟩
    change moveAt (idx ((φ j).prodMap ℝ y).2) _ = _
    rw [hi]
    change move j 1 _ = _
    rw [show Function.invFun (φ j).map ((φ j).prodMap ℝ y).2 = (y.1.2, y.2) from
      Function.leftInverse_invFun (hemb j).injective _]
    rfl
  have hcases : ∀ z : ℝ × X.carrier, ∃ j y, (φ j).prodMap ℝ y = z := fun z => by
    obtain ⟨w, hw⟩ := hidx z.2
    exact ⟨idx z.2, ((z.1, w.1), w.2), Prod.ext rfl hw⟩
  have hmove : ∀ j y, (y.1.1, move j 1 y) = (φ j).prodMap ℝ (Conical.contract 1 y) :=
    fun _ _ => rfl
  have hdom : ∀ {j} (y : (ℝ × EuclideanSpace ℝ (Fin (φ j).dim)) × OpenCone (φ j).link.carrier),
      y ∈ Conical.contractDomain 1 := fun {j} y => Conical.contractDomain_one ▸ mem_univ y
  let F : ℝ × X.carrier → ℝ × X.carrier := fun z => (z.1, s z)
  have hF : ∀ j y, F ((φ j).prodMap ℝ y) = (φ j).prodMap ℝ (Conical.contract 1 y) := fun j y =>
    (congrArg (Prod.mk y.1.1) (hs j y)).trans (hmove j y)
  have hopen : ∀ j, IsOpenEmbedding ((φ j).prodMap ℝ) := fun j =>
    (IsOpenEmbedding.id.prodMap (hemb j)).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have hjeq : ∀ {j j' y y'}, (φ j).prodMap ℝ y = (φ j').prodMap ℝ y' → j = j' :=
    fun {j j' y y'} h => (huniq ⟨_, rfl⟩).symm.trans
      (huniq ⟨_, (congrArg Prod.snd h).symm⟩)
  have hinj : Function.Injective F := fun z z' h => by
    obtain ⟨j, y, rfl⟩ := hcases z
    obtain ⟨j', y', rfl⟩ := hcases z'
    rw [hF, hF] at h
    obtain rfl := hjeq h
    have h' := congrArg (Conical.contract (-1)) ((hopen j).injective h)
    rw [Conical.contract_neg_contract (hdom y), Conical.contract_neg_contract (hdom y')] at h'
    rw [h']
  have hcont : ∀ j σ, ContinuousOn (Conical.contract σ)
      (Conical.contractDomain (i := (φ j).dim) (L := (φ j).link.carrier) σ) := fun j σ =>
    (Conical.smoothOn_contract (φ j).str σ).continuousOn
  have hembF : IsOpenEmbedding F := by
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun z => ?_) hinj
      fun W hW => ?_
    · obtain ⟨j, y, rfl⟩ := hcases z
      refine (hopen j).continuousAt_iff.1 ?_
      rw [show F ∘ (φ j).prodMap ℝ = (φ j).prodMap ℝ ∘ Conical.contract 1 from funext (hF j)]
      exact (hopen j).continuous.continuousAt.comp
        ((hcont j 1).continuousAt (Conical.contractDomain_one ▸ univ_mem))
    · have e : F '' W = ⋃ j, (φ j).prodMap ℝ ''
          (Conical.contractDomain (-1) ∩ Conical.contract (-1) ⁻¹' ((φ j).prodMap ℝ ⁻¹' W)) := by
        ext w
        simp only [mem_image, mem_iUnion, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨j, y, rfl⟩ := hcases z
          refine ⟨j, _, ⟨Conical.contract_mem (hdom y), ?_⟩, (hF j y).symm⟩
          rw [Conical.contract_neg_contract (hdom y)]
          exact hz
        · rintro ⟨j, y, ⟨hy, hy'⟩, rfl⟩
          refine ⟨_, hy', (hF j _).trans ?_⟩
          have := Conical.contract_neg_contract hy
          rw [neg_neg] at this
          rw [this]
      rw [e]
      exact isOpen_iUnion fun j => (hopen j).isOpenMap _ ((hcont j (-1)).isOpen_inter_preimage
        (Conical.isOpen_contractDomain _) (hW.preimage (hopen j).continuous))
  have hstrat : ∀ z, X.toStratifiedSpace.strat (s z) = X.toStratifiedSpace.strat z.2 := fun z => by
    obtain ⟨j, y, rfl⟩ := hcases z
    obtain ⟨-, G, hG, -⟩ := X.str.isStratifiedOpenEmbedding_map (hφ j)
    rw [hs]
    change X.toStratifiedSpace.strat ((φ j).map (drop j (Conical.contract 1 y))) =
      X.toStratifiedSpace.strat ((φ j).map (y.1.2, y.2))
    rw [← hG, G.comm, G.comm]
    refine congrArg G.base ?_
    change (φ j).link.openConeStrat (OpenCone.scale _ y.2) = (φ j).link.openConeStrat y.2
    rcases OpenCone.eq_apex_or_eq_mk y.2 with h | ⟨t, x, ht, h⟩
    · rw [h, OpenCone.scale_apex]
    · rw [h, OpenCone.scale_mk]
      show (if _ * t = 0 then _ else _) = if t = 0 then _ else _
      rw [if_neg (mul_ne_zero
        (by rw [← h]; exact (Real.toNNReal_pos.2 (Conical.damp_pos (hdom y).2)).ne') ht.ne'),
        if_neg ht.ne']
  have hsm : ∀ j σ, conicallySmoothLevel.SmoothOn (φ j).str (φ j).str
      (ℝ × EuclideanSpace ℝ (Fin (φ j).dim)) (EuclideanSpace ℝ (Fin (φ j).dim))
      (Conical.contractDomain σ) (fun y => drop j (Conical.contract σ y)) := fun j σ =>
    ((Conical.smoothOn_base (φ j).str (U := univ)
      (u := fun q : ℝ × EuclideanSpace ℝ (Fin (φ j).dim) => q.2) isOpen_univ
      contDiff_snd.contDiffOn (mapsTo_univ _ _)).comp
        (Conical.smoothOn_contract (φ j).str σ) (mapsTo_univ _ _)).congr fun _ _ => rfl
  refine ⟨s, finite_range _, Supplements.isOpenEmbeddingFamily_iff.2 ⟨hembF,
    fun w w' _ => iff_of_eq (congrArg₂ (· ≤ ·) (hstrat w) (hstrat w')),
    isConicallySmoothFamilyOn_of_charts fun z _ => ?_, fun k hk =>
      isConicallySmoothFamilyOn_of_charts fun w hw => ?_⟩, fun x => ?_, ?_, fun W hW hCW => ?_⟩
  · exact ⟨φ (idx z.2), hφ _, φ (idx z.2), hφ _, _, _, hidx z.2, hsm (idx z.2) 1,
      fun y _ => ⟨hdom y, hs _ y⟩⟩
  · obtain ⟨z, rfl⟩ := hw
    obtain ⟨j, y, rfl⟩ := hcases z
    refine ⟨φ j, hφ j, φ j, hφ j, _, _, ?_, hsm j (-1), fun v hv => ?_⟩
    · exact ⟨_, (congrArg Prod.snd (hF j y)).symm⟩
    · obtain ⟨z', hz'⟩ := hv
      obtain ⟨j', y', rfl⟩ := hcases z'
      obtain rfl := hjeq ((hF j' y').symm.trans hz')
      obtain rfl := (hopen j').injective ((hF j' y').symm.trans hz')
      refine ⟨Conical.contract_mem (hdom y'), ?_⟩
      rw [← hF, hk, Conical.contract_neg_contract (hdom y')]
      rfl
  · obtain ⟨j, y, hy⟩ := hcases (0, x)
    rw [← hy, hs]
    have h0 : y.1.1 = 0 := (congrArg Prod.fst hy :)
    obtain ⟨⟨r, p⟩, c⟩ := y
    subst h0
    show (φ j).map (drop j (Conical.contract 1 ((0, p), c))) = x
    rw [Conical.contract_zero]
    exact (congrArg Prod.snd hy :)
  · rintro r _ ⟨j, rfl⟩
    rw [show ((r, (φ j).map (0, OpenCone.apex)) : ℝ × X.carrier) =
      (φ j).prodMap ℝ ((r, 0), OpenCone.apex) from rfl, hs]
    show (φ j).map (drop j (Conical.contract 1 _)) = _
    rw [Conical.contract_centre]
  · have hev : ∀ᶠ r : ℝ in atTop, ∀ j y, y.1.1 = r → move j 1 y ∈ W := by
      refine eventually_all.2 fun j => ?_
      have hW' : (φ j).map ⁻¹' W ∈ 𝓝 ((0, OpenCone.apex) :
          EuclideanSpace ℝ (Fin (φ j).dim) × OpenCone (φ j).link.carrier) :=
        (hW.preimage (hemb j).continuous).mem_nhds (hCW ⟨j, rfl⟩)
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hW'
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
      obtain ⟨η, hη, hηv⟩ : ∃ η > (0 : ℝ), ∀ c : OpenCone (φ j).link.carrier,
          (OpenCone.radius c : ℝ) < η → c ∈ v := by
        by_contra h
        simp only [not_exists, not_and, not_forall] at h
        choose c hc hcv using fun n : ℕ => h (1 / (n + 1)) (by positivity)
        refine absurd (OpenCone.tendsto_nhds_apex (l := atTop) (f := c) ?_ hv) fun h' => ?_
        · rw [← NNReal.tendsto_coe]
          exact squeeze_zero (fun n => NNReal.coe_nonneg _) (fun n => (hc n).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        · obtain ⟨n, hn⟩ := Filter.Eventually.exists (f := atTop) (p := fun n => c n ∈ v) h'
          exact hcv n hn
      filter_upwards [eventually_gt_atTop (ε⁻¹ + η⁻¹), eventually_gt_atTop 0] with r hr hr0
      intro y hy
      have hrε : r⁻¹ < ε := (inv_lt_comm₀ hr0 hε).2 (by linarith [inv_pos.2 hη])
      have hrη : r⁻¹ < η := (inv_lt_comm₀ hr0 hη).2 (by linarith [inv_pos.2 hε])
      refine huv ⟨hεu (mem_ball_zero_iff.2 ?_), hηv _ ?_⟩
      · refine lt_of_le_of_lt ?_ hrε
        rw [show (drop j (Conical.contract 1 y)).1 = (Conical.contract 1 y).1.2 from rfl,
          Conical.norm_contract (hdom y), one_mul, hy]
        exact Conical.damp_mul_le hr0 (norm_nonneg _)
      · refine lt_of_le_of_lt ?_ hrη
        rw [show (drop j (Conical.contract 1 y)).2 = (Conical.contract 1 y).2 from rfl,
          Conical.radius_contract (hdom y), one_mul, hy]
        exact Conical.damp_mul_le hr0 (NNReal.coe_nonneg _)
    obtain ⟨r, hr⟩ := hev.exists
    refine ⟨r, fun x => ?_⟩
    obtain ⟨j, y, hy⟩ := hcases (r, x)
    rw [← hy, hs]
    exact hr j y (congrArg Prod.fst hy)

end Topology
