/-
The maps to the circle that measure the winding of the faces.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Cases

/-!
# A map of the exterior of the knot to the circle

The band less the knot is an open annulus and each side adds a solid torus to it. The position
along the band, taken `q q'` times, is the trace on the band of a multiple `q'` of the position in
the solid torus of the one side and `q` in that of the other, up to real functions, which extend
by Tietze's theorem. So the exterior of the knot maps to the circle with non-zero degree on each
side, and so does every level less a graph that holds its crossings with the knot.

## Main results

* `Manifold3.SeifertIsotopy.IsStripSide.exists_extension`: the map on one solid torus.
* `Manifold3.SeifertIsotopy.IsStripSide.exists_circleMap`: the map of the exterior.
* `Manifold3.SeifertIsotopy.IsStripSide.hasCircleMap`
-/

open Set Function Topology Filter Port
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {U U' : Set M}
  {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' t₀ t₀' : ℤ}

/-- The winding `m` times round a solid torus, corrected by a real function. -/
def sideCircle (m : ℤ) (R : SolidTorus → ℝ) (x : SolidTorus) : Circle :=
  x.1 ^ m * Circle.exp (R x)

theorem sideCircle_coverMap (m : ℤ) (R : SolidTorus → ℝ) (x : Cover) :
    sideCircle m R (coverMap x) = Circle.exp (m * x.1 + R (coverMap x)) := by
  show Circle.exp x.1 ^ m * _ = _
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add]

namespace IsStripSide

variable (B : IsBandMap γ α a) (hS : IsStripSide a U Φ ψ δ q t₀)
include B hS

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point of the boundary off the knot comes from inside the strip, from one period once. -/
theorem exists_rep_inside {x : SolidTorus} (hx : x ∉ openSolidTorus) (hγ : Φ x ∉ range γ) :
    ∃ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |z.1| < 1 ∧ coverMap (ψ z) = x := by
  obtain ⟨z, hz, rfl⟩ := hS.surj x hx
  refine ⟨z + (0, ((-⌊z.2⌋ : ℤ) : ℝ)), ⟨?_, ?_⟩, ?_, hS.coverMap_add_int z _⟩
  · simpa using abs_le.1 hz
  · simp only [Prod.snd_add, Int.cast_neg, mem_Icc]
    constructor <;> linarith [Int.floor_le z.2, Int.lt_floor_add_one z.2]
  · simpa using lt_of_le_of_ne hz fun he => hγ (hS.lift z hz ▸ edge_mem_range B he)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The map on one solid torus**: a real function off the knot which turns `m` times the
position there into `q m` times the position along the band. -/
theorem exists_extension (m : ℤ) :
    ∃ R : SolidTorus → ℝ, ContinuousOn R (Φ ⁻¹' (range γ)ᶜ) ∧ ∀ z : ℝ × ℝ, |z.1| < 1 →
      sideCircle m R (coverMap (ψ z)) = Circle.exp (2 * π * q * m * z.2) := by
  classical
  set X : Set SolidTorus := Φ ⁻¹' (range γ)ᶜ
  set Z : Set X := {x | (x : SolidTorus) ∉ openSolidTorus}
  have hZ : IsClosed Z := (isOpen_openSolidTorus.preimage continuous_subtype_val).isClosed_compl
  set K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  -- the function on the strip
  let f : ℝ × ℝ → ℝ := fun z => 2 * π * q * m * z.2 - m * (ψ z).1
  have hfc : Continuous f := (continuous_const.mul continuous_snd).sub
    (continuous_const.mul (continuous_fst.comp ψ.continuous))
  have hfper : ∀ (z : ℝ × ℝ) (k : ℤ), f (z + (0, (k : ℝ))) = f z := fun z k => by
    have h : Periodic f ((0, 1) : ℝ × ℝ) := fun z => by
      simp only [f, hS.period, shift_apply, Prod.snd_add]
      ring
    simpa using h.zsmul k z
  choose r hrK hrlt hr using fun x : Z => hS.exists_rep_inside B (x := (x : X)) x.2 x.1.2
  have hRz : ∀ (z : ℝ × ℝ), |z.1| < 1 → ∀ x : Z, coverMap (ψ z) = ((x : X) : SolidTorus) →
      f (r x) = f z := fun z hz x hx => by
    obtain ⟨k, hk⟩ := eq_add_int_of_eq B (z := z) (z' := r x) hz (hrlt x).le
      (by rw [← hS.lift _ (hrlt x).le, ← hS.lift z hz.le, hr x, hx])
    rw [hk, hfper]
  -- continuity by the closed map of one period
  let T : Set SolidTorus := openSolidTorusᶜ ∩ X
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let p : C(K, SolidTorus) := ⟨fun z => coverMap (ψ z), by fun_prop⟩
  have hpc : IsClosedMap (T.restrictPreimage p) :=
    p.continuous.isClosedMap.restrictPreimage T
  have hpsurj : Surjective (T.restrictPreimage p) := fun x => by
    obtain ⟨z, hz, -, hzx⟩ := hS.exists_rep_inside B x.2.1 x.2.2
    exact ⟨⟨⟨z, hz⟩, by rw [mem_preimage]; exact (show p ⟨z, hz⟩ = x from hzx) ▸ x.2⟩,
      Subtype.ext hzx⟩
  let toZ : T → Z := fun x => ⟨⟨x, x.2.2⟩, x.2.1⟩
  have hq : IsQuotientMap (T.restrictPreimage p) :=
    hpc.isQuotientMap (p.continuous.restrictPreimage) hpsurj
  have hR0 : Continuous fun x : T => f (r (toZ x)) := by
    refine hq.continuous_iff.2 ((hfc.comp (continuous_subtype_val.comp continuous_subtype_val)).congr
      fun z => (hRz _ ?_ (toZ (T.restrictPreimage p z)) rfl).symm)
    refine lt_of_le_of_ne (abs_le.2 z.1.2.1) fun he => z.2.2 ?_
    show Φ (coverMap (ψ z.1)) ∈ range γ
    rw [hS.lift _ he.le]
    exact edge_mem_range B he
  have hR1 : Continuous fun x : Z => f (r x) :=
    hR0.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      fun x : Z => (⟨x.2, x.1.2⟩ : ((x : X) : SolidTorus) ∈ T))
  obtain ⟨R, hR⟩ := ContinuousMap.exists_restrict_eq hZ ⟨_, hR1⟩
  refine ⟨fun x => if hx : x ∈ X then R ⟨x, hx⟩ else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact R.continuous.congr fun x => by rw [domRestrict_apply, dif_pos x.2]
  · have hzX : coverMap (ψ z) ∈ X := fun hr' => B.interior_off z hz (hS.lift z hz.le ▸ hr')
    have hval := DFunLike.congr_fun hR ⟨⟨_, hzX⟩, hS.boundary z hz.le⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at hval
    rw [sideCircle_coverMap, dif_pos hzX, hval, hRz z hz ⟨⟨_, hzX⟩, hS.boundary z hz.le⟩ rfl]
    congr 1
    simp only [f]
    ring

variable [T2Space M] (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (hUU : Disjoint U U')
  (hcompl : U ∪ U' = (a '' strip)ᶜ)
include hS' hUU hcompl

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The map of the exterior of the knot**, winding `q'` times on the one side. -/
theorem exists_circleMap :
    ∃ (g : M → Circle) (R : SolidTorus → ℝ), ContinuousOn g (range γ)ᶜ ∧
      ContinuousOn R (Φ ⁻¹' (range γ)ᶜ) ∧
      ∀ x ∈ openSolidTorus, g (Φ x) = sideCircle q' R x := by
  classical
  obtain ⟨R, hRc, hR⟩ := hS.exists_extension B q'
  obtain ⟨R', hRc', hR'⟩ := hS'.exists_extension B q
  have hband : ∀ {z : ℝ × ℝ}, z ∈ strip → a z ∉ U ∧ a z ∉ U' := fun {z} hz =>
    ⟨fun h => hcompl.subset (Or.inl h) (mem_image_of_mem a hz),
      fun h => hcompl.subset (Or.inr h) (mem_image_of_mem a hz)⟩
  let g : M → Circle := fun p =>
    if hp : ∃ x ∈ openSolidTorus, Φ x = p then sideCircle q' R hp.choose
    else if hp' : ∃ x ∈ openSolidTorus, Φ' x = p then sideCircle q R' hp'.choose
    else if hb : ∃ z ∈ strip, a z = p then Circle.exp (2 * π * q * q' * hb.choose.2) else 1
  have hnot : ∀ p, p ∉ U → ¬∃ x ∈ openSolidTorus, Φ x = p := fun p hp ⟨x, hx, he⟩ =>
    hp (he ▸ hS.image_eq.subset (mem_image_of_mem Φ hx))
  have hnot' : ∀ p, p ∉ U' → ¬∃ x ∈ openSolidTorus, Φ' x = p := fun p hp ⟨x, hx, he⟩ =>
    hp (he ▸ hS'.image_eq.subset (mem_image_of_mem Φ' hx))
  have hgU : ∀ x ∈ openSolidTorus, g (Φ x) = sideCircle q' R x := fun x hx => by
    have he : ∃ y ∈ openSolidTorus, Φ y = Φ x := ⟨x, hx, rfl⟩
    have hxx : he.choose = x := congrArg Subtype.val (hS.isOpenEmbedding.injective
      (a₁ := (⟨he.choose, he.choose_spec.1⟩ : openSolidTorus)) (a₂ := ⟨x, hx⟩) he.choose_spec.2)
    simp only [g, dif_pos he, hxx]
  have hgU' : ∀ x ∈ openSolidTorus, g (Φ' x) = sideCircle q R' x := fun x hx => by
    have he : ∃ y ∈ openSolidTorus, Φ' y = Φ' x := ⟨x, hx, rfl⟩
    have hxU : Φ' x ∉ U := disjoint_right.1 hUU (hS'.image_eq.subset (mem_image_of_mem Φ' hx))
    have hxx : he.choose = x := congrArg Subtype.val (hS'.isOpenEmbedding.injective
      (a₁ := (⟨he.choose, he.choose_spec.1⟩ : openSolidTorus)) (a₂ := ⟨x, hx⟩) he.choose_spec.2)
    simp only [g, dif_neg (hnot _ hxU), dif_pos he, hxx]
  have hgB : ∀ z : ℝ × ℝ, |z.1| < 1 → g (a z) = Circle.exp (2 * π * q * q' * z.2) := fun z hz => by
    have he : ∃ w ∈ strip, a w = a z := ⟨z, hz.le, rfl⟩
    simp only [g, dif_neg (hnot _ (hband hz.le).1), dif_neg (hnot' _ (hband hz.le).2), dif_pos he]
    obtain ⟨k, hk⟩ := eq_add_int_of_eq B hz he.choose_spec.1 he.choose_spec.2
    rw [Circle.exp_eq_exp, hk]
    exact ⟨q * q' * k, by simp only [Prod.snd_add]; push_cast; ring⟩
  -- on each solid torus
  have hX : ∀ x ∈ Φ ⁻¹' (range γ)ᶜ, g (Φ x) = sideCircle q' R x := fun x hx => by
    by_cases ho : x ∈ openSolidTorus
    · exact hgU x ho
    obtain ⟨z, -, hz, rfl⟩ := hS.exists_rep_inside B ho hx
    rw [hS.lift z hz.le, hgB z hz, hR z hz]
  have hX' : ∀ x ∈ Φ' ⁻¹' (range γ)ᶜ, g (Φ' x) = sideCircle q R' x := fun x hx => by
    by_cases ho : x ∈ openSolidTorus
    · exact hgU' x ho
    obtain ⟨z, -, hz, rfl⟩ := hS'.exists_rep_inside B ho hx
    rw [hS'.lift z hz.le, hgB z hz, hR' z hz]
    congr 1
    ring
  refine ⟨g, R, ?_, hRc, hgU⟩
  rw [continuousOn_iff_continuous_domRestrict]
  set W : Set M := (range γ)ᶜ
  have hcov : Surjective (Sum.elim (W.restrictPreimage Φ) (W.restrictPreimage Φ')) := fun p => by
    by_cases hb : (p : M) ∈ a '' strip
    · obtain ⟨z, hz, hzp⟩ := hb
      have hzW : coverMap (ψ z) ∈ Φ ⁻¹' W := by
        rw [mem_preimage, hS.lift z hz, hzp]
        exact p.2
      exact ⟨Sum.inl ⟨coverMap (ψ z), hzW⟩, Subtype.ext ((hS.lift z hz).trans hzp)⟩
    · rcases hcompl.superset hb with hp | hp
      · obtain ⟨x, -, hx⟩ := hS.image_eq.superset hp
        exact ⟨Sum.inl ⟨x, show Φ x ∈ W from hx ▸ p.2⟩, Subtype.ext hx⟩
      · obtain ⟨x, -, hx⟩ := hS'.image_eq.superset hp
        exact ⟨Sum.inr ⟨x, show Φ' x ∈ W from hx ▸ p.2⟩, Subtype.ext hx⟩
  have hq : IsQuotientMap (Sum.elim (W.restrictPreimage Φ) (W.restrictPreimage Φ')) :=
    ((Φ.continuous.isClosedMap.restrictPreimage W).sumElim
      (Φ'.continuous.isClosedMap.restrictPreimage W)).isQuotientMap
      (Φ.continuous.restrictPreimage.sumElim Φ'.continuous.restrictPreimage) hcov
  have hside : ∀ (m : ℤ) (F : SolidTorus → ℝ) (S : Set SolidTorus), ContinuousOn F S →
      Continuous fun x : S => sideCircle m F x := fun m F S hF =>
    ((continuous_zpow m).comp (continuous_fst.comp continuous_subtype_val)).mul
      (Circle.exp.continuous.comp hF.domRestrict)
  refine hq.continuous_iff.2 (continuous_sum_dom.2 ⟨(hside q' R _ hRc).congr fun x => ?_,
    (hside q R' _ hRc').congr fun x => ?_⟩)
  · exact (hX x x.2).symm
  · exact (hX' x x.2).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The circle map of a level**, for the first side. -/
theorem hasCircleMap {n : ℕ} {h : M → ℝ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ}
    {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = t}}
    {c : ZMod n → C(I, {y : M // h y = t})} (G : IsBandGraph γ a h t τ θ θ' w P c)
    (hq' : q' ≠ 0) :
    HasCircleMap ⟨Subtype.val, continuous_subtype_val⟩ (graph P c) Φ := by
  obtain ⟨g, R, hg, hR, hgR⟩ := hS.exists_circleMap B hS' hUU hcompl
  refine ⟨fun y => g y, q', R, ?_, hq', hR.mono fun x hx hγ => ?_, fun x y hx hy => ?_⟩
  · exact hg.comp continuous_subtype_val.continuousOn fun y hy hγ =>
      hy (Or.inl ((G.vertices y).2 hγ))
  · obtain ⟨s, hs⟩ := hγ
    refine hcompl.subset (Or.inl (hS.image_eq.subset (mem_image_of_mem Φ hx))) ⟨(-1, s / α), ?_, ?_⟩
    · simp [strip]
    · rw [B.left_edge, mul_div_cancel₀ _ (by exact_mod_cast (by have := B.two_le; omega : α ≠ 0)), hs]
  · show g (y : M) = _
    rw [show (y : M) = Φ (coverMap x) from hy, hgR _ hx, sideCircle_coverMap]

end IsStripSide

end Manifold3.SeifertIsotopy

end
