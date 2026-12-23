/-
Universal covers of tori, annuli and discs of a cusp part in the universal cover.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspCover
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.CuspPlane
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Lifted cusps

A component of an injective cusp part that is a torus is covered in the universal cover by a
plane, one that is an annulus by a strip whose open part is a plane, and a disc lifts
homeomorphically.

## Main definitions

* `Manifold3.Hyperbolisation.HasCuspCases K Q`: tori, annuli and discs with their frontier in `Q`.
* `Manifold3.Hyperbolisation.planeToStrip`: the plane as the open strip.

## Main results

* `Manifold3.Hyperbolisation.exists_torus_plane`
* `Manifold3.Hyperbolisation.exists_annulus_strip`
* `Manifold3.Hyperbolisation.exists_lifted_disc`
* `Manifold3.Hyperbolisation.HasCuspCases.mem_closure_inner`
-/

noncomputable section

open Set Metric Function Topology Filter Complex
open scoped Real

namespace Manifold3.Hyperbolisation

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}

/-- Each component of `K` is a torus that misses `Q`, an annulus that meets `Q` in its two
circles or a disc that meets it in its circle. -/
def HasCuspCases (K Q : Set M) : Prop :=
  ∀ x ∈ K, (Disjoint (connectedComponentIn K x) Q ∧
      Nonempty (Circle × Circle ≃ₜ connectedComponentIn K x)) ∨
    (∃ e : Circle × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn K x,
      ∀ z, (e z : M) ∈ Q ↔ |(z.2 : ℝ)| = 1) ∨
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn K x, ∀ z, (e z : M) ∈ Q ↔ ‖(z : ℂ)‖ = 1

/-- A frontier point is near inner points. -/
theorem HasCuspCases.mem_closure_inner {K Q : Set M} (h : HasCuspCases K Q) {z : M} (hzK : z ∈ K)
    (hz : z ∈ Q) : z ∈ closure (K \ Q) := by
  have hcl : (1 : ℝ) ∈ closure (Ico 0 1) := by rw [closure_Ico (by norm_num)]; simp
  rcases h z hzK with ⟨hd, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact absurd hz (disjoint_left.1 hd (mem_connectedComponentIn hzK))
  · obtain ⟨⟨u, y⟩, hy⟩ := e.surjective ⟨z, mem_connectedComponentIn hzK⟩
    have hy1 : |(y : ℝ)| = 1 := (he (u, y)).1 (by rw [hy]; exact hz)
    let g : ℝ → M := fun s => e (u, projIcc (-1) 1 (by norm_num) (s * y))
    have hg : g 1 = z := by simp only [g, one_mul, projIcc_val, hy]
    rw [← hg]
    refine closure_mono ?_ (image_closure_subset_closure_image (f := g) (by fun_prop) ⟨1, hcl, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨connectedComponentIn_subset _ _ (e _).2, fun hQ => ?_⟩
    have hlt : |s * (y : ℝ)| < 1 := by
      rw [abs_mul, hy1, mul_one, abs_of_nonneg hs.1]
      exact hs.2
    have := (he _).1 hQ
    rw [projIcc_of_mem _ ⟨(abs_le.1 hlt.le).1, (abs_le.1 hlt.le).2⟩] at this
    exact hlt.ne this
  · obtain ⟨x, hx⟩ := e.surjective ⟨z, mem_connectedComponentIn hzK⟩
    have hx1 : ‖(x : ℂ)‖ = 1 := (he x).1 (by rw [hx]; exact hz)
    let t : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
    have ht : ∀ s, ((t s : ℂ) * x) ∈ closedBall (0 : ℂ) 1 := fun s => by
      rw [mem_closedBall_zero_iff, norm_mul, hx1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one s).2.1]
      exact (projIcc (0 : ℝ) 1 zero_le_one s).2.2
    let g : ℝ → M := fun s => e ⟨_, ht s⟩
    have hg : g 1 = z := by
      simp only [g, t, projIcc_right, ofReal_one, one_mul, Subtype.coe_eta, hx]
    rw [← hg]
    refine closure_mono ?_ (image_closure_subset_closure_image (f := g) (by fun_prop) ⟨1, hcl, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨connectedComponentIn_subset _ _ (e _).2, fun hQ => ?_⟩
    have := (he _).1 hQ
    simp only [t, projIcc_of_mem _ (Ico_subset_Icc_self hs), norm_mul, hx1, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hs.1] at this
    exact hs.2.ne this

/-- The lifted component over a component is the lifted component over the set. -/
theorem connectedComponentIn_preimage_component (hp : Continuous p) (K : Set M) {w : W}
    (hw : p w ∈ K) :
    connectedComponentIn (p ⁻¹' connectedComponentIn K (p w)) w =
      connectedComponentIn (p ⁻¹' K) w := by
  refine Subset.antisymm
    (connectedComponentIn_mono w (preimage_mono (connectedComponentIn_subset _ _)))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hw)
      fun y hy => ?_)
  exact (isPreconnected_connectedComponentIn.image p hp.continuousOn).subset_connectedComponentIn
    ⟨w, mem_connectedComponentIn (F := p ⁻¹' K) hw, rfl⟩
    ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
    ⟨y, hy, rfl⟩

/-- A plane that covers a part open in `B` is open in what lies over `B`. -/
private theorem isOpen_image_of_part (hp : Continuous p) {X : Type} [TopologicalSpace X]
    {φ : X → W} {B Z Z₀ : Set M} {Q : Set M} {ι : ℂ → X} (hι : IsOpenMap ι)
    (hφ : ∀ U : Set X, IsOpen U → ∃ O, IsOpen O ∧ φ '' U = p ⁻¹' Z ∩ O) (hZB : Z ⊆ B)
    (hZ₀ : Z₀ = Z \ Q) (hint : ∀ z, p (φ (ι z)) ∉ Q)
    (hopen : ∃ O, IsOpen O ∧ Z₀ = B ∩ O) (U : Set ℂ) (hU : IsOpen U) :
    ∃ O, IsOpen O ∧ (φ ∘ ι) '' U = p ⁻¹' B ∩ O := by
  obtain ⟨O, hO, hOU⟩ := hφ _ (hι U hU)
  obtain ⟨O', hO', hO'Z⟩ := hopen
  refine ⟨O ∩ p ⁻¹' O', hO.inter (hO'.preimage hp), ?_⟩
  rw [image_comp, hOU]
  ext w
  constructor
  · intro hw
    obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hOU.ge hw
    exact ⟨hZB hw.1, hw.2, (hO'Z.le (hZ₀.ge ⟨hw.1, hint z⟩)).2⟩
  · rintro ⟨hB, hwO, hwO'⟩
    exact ⟨(hZ₀.le (hO'Z.ge ⟨hB, hwO'⟩)).1, hwO⟩

variable {K Q B : Set M}

/-- **A lifted torus is a plane.** -/
theorem exists_torus_plane (hp : Canon.IsUniversalCover p) (hinj : IsPi1Injective K) (hKB : K ⊆ B)
    {w : W} (hw : p w ∈ K) (hd : Disjoint (connectedComponentIn K (p w)) Q)
    (e : Circle × Circle ≃ₜ connectedComponentIn K (p w))
    (hopen : ∃ O, IsOpen O ∧ connectedComponentIn K (p w) \ Q = B ∩ O) :
    ∃ (φ : C(ℂ, W)) (G : AddSubgroup ℂ), IsCuspPlane p B φ G ∧
      range φ = connectedComponentIn (p ⁻¹' K) w := by
  let q : ℂ → connectedComponentIn K (p w) := fun z => e (Circle.exp z.re, Circle.exp z.im)
  have hq : IsCoveringMap q :=
    ((Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).comp_homeomorph
      equivRealProdCLM.toHomeomorph).homeomorph_comp e
  have hqs : Surjective q := fun y => by
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    obtain ⟨b, rfl⟩ := Circle.exp_surjective v
    exact ⟨⟨a, b⟩, rfl⟩
  have := (hq.isQuotientMap hqs).locallyPathConnectedSpace
  obtain ⟨x₀, hx₀⟩ := hqs ⟨p w, mem_connectedComponentIn hw⟩
  obtain ⟨φ, -, hφq, hφe, hφr, hφo⟩ := exists_lift_embedding hp
    (IsPi1Injective.connectedComponentIn hinj (p w)) hq (congrArg Subtype.val hx₀).symm
  rw [connectedComponentIn_preimage_component hp.isCoveringMap.continuous K hw] at hφr
  let G : AddSubgroup ℂ :=
    { carrier := {g | Circle.exp g.re = 1 ∧ Circle.exp g.im = 1}
      add_mem' := fun h h' => ⟨by rw [add_re, Circle.exp_add, h.1, h'.1, one_mul],
        by rw [add_im, Circle.exp_add, h.2, h'.2, one_mul]⟩
      zero_mem' := by simp
      neg_mem' := fun h => ⟨by rw [neg_re, Circle.exp_neg, h.1, inv_one],
        by rw [neg_im, Circle.exp_neg, h.2, inv_one]⟩ }
  refine ⟨φ, G, ⟨hφe.injective, fun U hU => ?_, fun g hg => ?_, fun z z' => ?_⟩, hφr⟩
  · exact isOpen_image_of_part hp.isCoveringMap.continuous (ι := id) IsOpenMap.id hφo
      ((connectedComponentIn_subset _ _).trans hKB) rfl
      (fun z h => disjoint_left.1 hd (by rw [id, hφq]; exact (q z).2) h) hopen U hU
  · obtain ⟨a, ha⟩ := Circle.exp_eq_one.1 hg.1
    obtain ⟨b, hb⟩ := Circle.exp_eq_one.1 hg.2
    exact ⟨a, b, Complex.ext (by simp [ha]; ring) (by simp [hb]; ring)⟩
  · show _ ↔ Circle.exp (z' - z).re = 1 ∧ Circle.exp (z' - z).im = 1
    rw [hφq, hφq, SetCoe.ext_iff, e.injective.eq_iff, Prod.mk.injEq, sub_re, sub_im,
      Circle.exp_sub, Circle.exp_sub, div_eq_one, div_eq_one, eq_comm,
      eq_comm (a := Circle.exp z.im)]

/-- The plane as the open strip, with the real axis across it. -/
def planeToStrip : C(ℂ, ℝ × Icc (-1 : ℝ) 1) where
  toFun z := (z.im, ⟨2 / π * Real.arctan z.re, by
    have h1 := Real.neg_pi_div_two_lt_arctan z.re
    have h2 := Real.arctan_lt_pi_div_two z.re
    have hπ := Real.pi_pos
    constructor <;> rw [div_mul_eq_mul_div]
    · rw [le_div_iff₀ hπ]; linarith
    · rw [div_le_iff₀ hπ]; linarith⟩)
  continuous_toFun := by fun_prop

/-- The image of the plane is the open strip. -/
theorem range_planeToStrip : range planeToStrip = {x | |(x.2 : ℝ)| < 1} := by
  have hπ := Real.pi_pos
  ext ⟨a, t, ht⟩
  constructor
  · rintro ⟨z, hz⟩
    have h1 := Real.neg_pi_div_two_lt_arctan z.re
    have h2 := Real.arctan_lt_pi_div_two z.re
    have : t = 2 / π * Real.arctan z.re := (congrArg (fun x => (x.2 : ℝ)) hz).symm
    show |t| < 1
    rw [this, abs_lt, div_mul_eq_mul_div, lt_div_iff₀ hπ, div_lt_iff₀ hπ]
    constructor <;> linarith
  · intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |t| < 1 from h)
    refine ⟨⟨Real.tan (π / 2 * t), a⟩, Prod.ext rfl (Subtype.ext ?_)⟩
    show 2 / π * Real.arctan (Real.tan (π / 2 * t)) = t
    rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp

/-- The plane is open in the strip. -/
theorem isOpenEmbedding_planeToStrip : IsOpenEmbedding planeToStrip := by
  have he : IsOpenEmbedding fun z : ℂ => (z.im, Real.arctan z.re) := by
    have : IsOpenEmbedding Real.arctan :=
      IsOpen.isOpenEmbedding_subtypeVal (isOpen_Ioo (a := -(π / 2)) (b := π / 2)) |>.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
    exact (IsOpenEmbedding.id.prodMap this).comp
      (equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)).isOpenEmbedding
  have h2 : IsOpenEmbedding fun z : ℂ => (z.im, 2 / π * Real.arctan z.re) :=
    (IsOpenEmbedding.id.prodMap
      (Homeomorph.mulLeft₀ (2 / π) (by positivity)).isOpenEmbedding).comp he
  refine .of_continuous_injective_isOpenMap planeToStrip.continuous (fun z z' h => ?_)
    fun U hU => ?_
  · exact h2.injective (congrArg (fun x => (x.1, (x.2 : ℝ))) h)
  · have : planeToStrip '' U = Prod.map id Subtype.val ⁻¹'
        ((fun z : ℂ => (z.im, 2 / π * Real.arctan z.re)) '' U) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, hz, Prod.ext (congrArg Prod.fst hzx :) (Subtype.ext (congrArg Prod.snd hzx :))⟩
    rw [this]
    exact (h2.isOpenMap U hU).preimage (by fun_prop)

/-- **A lifted annulus is a strip**, and its open part a plane. -/
theorem exists_annulus_strip (hp : Canon.IsUniversalCover p) (hinj : IsPi1Injective K)
    (hKB : K ⊆ B) {w : W} (hw : p w ∈ K)
    (e : Circle × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn K (p w))
    (he : ∀ z, (e z : M) ∈ Q ↔ |(z.2 : ℝ)| = 1)
    (hopen : ∃ O, IsOpen O ∧ connectedComponentIn K (p w) \ Q = B ∩ O) :
    ∃ (φ : C(ℝ × Icc (-1 : ℝ) 1, W)) (G : AddSubgroup ℂ), IsEmbedding φ ∧
      range φ = connectedComponentIn (p ⁻¹' K) w ∧ (∀ g, g ∈ G ↔ g.re = 0 ∧ Circle.exp g.im = 1) ∧
      (∀ x, p (φ x) ∈ Q ↔ |(x.2 : ℝ)| = 1) ∧ IsCuspPlane p B (φ.comp planeToStrip) G ∧
      range (φ.comp planeToStrip) = connectedComponentIn (p ⁻¹' K) w \ p ⁻¹' Q := by
  have hI : LocallyPathConnectedSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
  have : SimplyConnectedSpace (ℝ × Icc (-1 : ℝ) 1) := SimplyConnectedSpace.prod
  let q : ℝ × Icc (-1 : ℝ) 1 → connectedComponentIn K (p w) := fun x => e (Circle.exp x.1, x.2)
  have hq : IsCoveringMap q :=
    (Circle.isCoveringMap_exp.prodMap IsCoveringMap.id).homeomorph_comp e
  have hqs : Surjective q := fun y => by
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    exact ⟨⟨a, v⟩, rfl⟩
  have := (hq.isQuotientMap hqs).locallyPathConnectedSpace
  obtain ⟨x₀, hx₀⟩ := hqs ⟨p w, mem_connectedComponentIn hw⟩
  obtain ⟨φ, -, hφq, hφe, hφr, hφo⟩ := exists_lift_embedding hp
    (IsPi1Injective.connectedComponentIn hinj (p w)) hq (congrArg Subtype.val hx₀).symm
  rw [connectedComponentIn_preimage_component hp.isCoveringMap.continuous K hw] at hφr
  have hQ : ∀ x, p (φ x) ∈ Q ↔ |(x.2 : ℝ)| = 1 := fun x => by rw [hφq]; exact he _
  let G : AddSubgroup ℂ :=
    { carrier := {g | g.re = 0 ∧ Circle.exp g.im = 1}
      add_mem' := fun h h' => ⟨by rw [add_re, h.1, h'.1, add_zero],
        by rw [add_im, Circle.exp_add, h.2, h'.2, one_mul]⟩
      zero_mem' := by simp
      neg_mem' := fun h => ⟨by rw [neg_re, h.1, neg_zero],
        by rw [neg_im, Circle.exp_neg, h.2, inv_one]⟩ }
  refine ⟨φ, G, hφe, hφr, fun g => Iff.rfl, hQ, ⟨hφe.injective.comp
    isOpenEmbedding_planeToStrip.injective, fun U hU => ?_, fun g hg => ?_, fun z z' => ?_⟩, ?_⟩
  · refine isOpen_image_of_part hp.isCoveringMap.continuous
      isOpenEmbedding_planeToStrip.isOpenMap hφo ((connectedComponentIn_subset _ _).trans hKB) rfl
      (fun z h => ?_) hopen U hU
    have : planeToStrip z ∈ {x : ℝ × Icc (-1 : ℝ) 1 | |(x.2 : ℝ)| < 1} :=
      range_planeToStrip ▸ mem_range_self z
    exact (ne_of_lt this) ((hQ _).1 h)
  · obtain ⟨b, hb⟩ := Circle.exp_eq_one.1 hg.2
    exact ⟨0, b, Complex.ext (by simp [hg.1]) (by simp [hb]; ring)⟩
  · show p (φ (planeToStrip z)) = p (φ (planeToStrip z')) ↔
      (z' - z).re = 0 ∧ Circle.exp (z' - z).im = 1
    rw [hφq, hφq, SetCoe.ext_iff, e.injective.eq_iff, Prod.mk.injEq, sub_re, sub_im,
      Circle.exp_sub, div_eq_one, sub_eq_zero, Subtype.ext_iff]
    show Circle.exp z.im = Circle.exp z'.im ∧
      2 / π * Real.arctan z.re = 2 / π * Real.arctan z'.re ↔ _
    rw [mul_right_inj' (by positivity), Real.arctan_inj, and_comm, eq_comm,
      eq_comm (a := Circle.exp z.im)]
  · rw [ContinuousMap.coe_comp, range_comp, range_planeToStrip, ← hφr]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, fun h => (ne_of_lt hx) ((hQ x).1 h)⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      exact ⟨x, lt_of_le_of_ne (abs_le.2 x.2.2) fun h => hy ((hQ x).2 h), rfl⟩

/-- **A disc lifts homeomorphically**, with a compact lifted frontier. -/
theorem exists_lifted_disc (hp : Canon.IsUniversalCover p) (hinj : IsPi1Injective K) {w : W}
    (hw : p w ∈ K) (e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn K (p w)) :
    ∃ φ : C(closedBall (0 : ℂ) 1, W), IsEmbedding φ ∧ (∀ x, p (φ x) = e x) ∧
      range φ = connectedComponentIn (p ⁻¹' K) w := by
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have := e.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨x₀, hx₀⟩ := e.surjective ⟨p w, mem_connectedComponentIn hw⟩
  obtain ⟨φ, -, hφq, hφe, hφr, -⟩ := exists_lift_embedding hp
    (IsPi1Injective.connectedComponentIn hinj (p w)) e.isCoveringMap
    (congrArg Subtype.val hx₀).symm
  exact ⟨φ, hφe, hφq, hφr.trans
    (connectedComponentIn_preimage_component hp.isCoveringMap.continuous K hw)⟩

end Manifold3.Hyperbolisation

end
