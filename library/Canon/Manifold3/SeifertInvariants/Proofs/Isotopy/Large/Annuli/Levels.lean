/-
Disjoint annuli over a fibred boundary torus are vertical in some fibration of the solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Annulus.Absorb
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Annulus.SideCoordinates
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Annuli.ModelCollar
import Canon.Manifold3.TorusDecomposition.Proofs.TubeFill

/-!
# Annuli between fibres of the boundary are levels of a fibration

The boundary of the solid torus is fibred by circles that wind around the core, and finitely many
disjoint thickened annuli have their rims on these circles. Then a homeomorphism to a fibred
solid torus takes the circles and all circles of the annuli to fibres.

Route: an innermost annulus cuts off a product along the fibred boundary. The rest is again a
solid torus with fibred boundary, and the product goes back in along a collar of fibres.

## Main results

* `Manifold3.SeifertIsotopy.exists_fibredLevels`
-/

noncomputable section

open Set Function Topology Metric Real Filter
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Canon

/-- A homeomorphism from the solid torus to the model keeps the boundary. -/
theorem norm_fst_eq_one_iff (G : SolidTorus ≃ₜ closedBall (0 : ℂ) 1 × Circle) (x : SolidTorus) :
    ‖((G x).1 : ℂ)‖ = 1 ↔ ‖(x.2 : ℂ)‖ = 1 := by
  let F : SolidTorus ≃ₜ SolidTorus := G.trans (Homeomorph.prodComm _ _)
  rw [← mem_manifoldBoundary_solidTorus_iff x,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff F.toOpenPartialHomeomorph (mem_univ x),
    mem_manifoldBoundary_solidTorus_iff]
  rfl

/-- A loop along a circle of fibred coordinates is not null-homotopic. -/
theorem not_nullhomotopic_fst_slice {Φ : Torus ≃ₜ Torus}
    (hΦ : ¬ (⟨fun z => (Φ.symm (1, z)).1, by fun_prop⟩ : C(Circle, Circle)).Nullhomotopic)
    {l : C(Circle, Torus)} (hl : Injective l) (u : Circle) (hu : ∀ z, (Φ (l z)).1 = u) :
    ¬ (ContinuousMap.fst.comp l).Nullhomotopic := fun hn => by
  let μ₀ : Circle → Circle := fun z => (Φ (l z)).2
  have hμc : Continuous μ₀ := continuous_snd.comp (Φ.continuous.comp l.continuous)
  have hμi : Injective μ₀ := fun a b hab =>
    hl (Φ.injective (Prod.ext ((hu a).trans (hu b).symm) hab))
  let μ : Circle ≃ₜ Circle := hμc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective μ₀ ⟨hμi, surjective_of_injective_circle hμc hμi⟩)
  have hl' : ∀ z, l z = Φ.symm (u, μ z) := fun z =>
    Φ.eq_symm_apply.2 (Prod.ext (hu z) rfl)
  obtain ⟨β, hβ⟩ := Circle.exp_surjective u
  obtain ⟨y, hy⟩ := hn.comp_left (μ.symm : C(Circle, Circle))
  refine hΦ ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
  refine ⟨⟨⟨fun x => (Φ.symm (Circle.exp (x.1 * β), x.2)).1, by fun_prop⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · simp
  · show (Φ.symm (Circle.exp (1 * β), z)).1 = (l (μ.symm z)).1
    rw [one_mul, hβ, hl', μ.apply_symm_apply]

/-- The part of an embedded product below a height is open when the part off the top is. -/
theorem isOpen_image_lt {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] {e : K × I → X}
    (he : IsEmbedding e) (ho : IsOpen (e '' {x | x.2 ≠ 1})) {s : ℝ} (hs : s ≤ 1) :
    IsOpen (e '' {x | (x.2 : ℝ) < s}) := by
  obtain ⟨O, hO, hOe⟩ := he.isInducing.isOpen_iff.1
    (isOpen_lt (by fun_prop) continuous_const : IsOpen {x : K × I | (x.2 : ℝ) < s})
  convert hO.inter ho using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hOe.ge hx, x, fun e' => (lt_of_lt_of_le hx hs).ne (congrArg Subtype.val e'), rfl⟩
  · rintro ⟨hyO, x, -, rfl⟩
    exact ⟨x, hOe.le hyO, rfl⟩

/-- Near a compact bottom an open condition holds on a whole band. -/
theorem exists_pos_forall_abs_le {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] {g : K × ℝ → X} (hg : Continuous g) {U : Set X} (hU : IsOpen U)
    (h0 : ∀ a, g (a, 0) ∈ U) : ∃ ε > 0, ∀ a, ∀ t : ℝ, |t| ≤ ε → g (a, t) ∈ U := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (s := (univ : Set K)) isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hg) fun ⟨a, t⟩ ⟨_, (ht : t = 0)⟩ =>
      ht.symm ▸ h0 a
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨ε / 2, half_pos hε, fun a t ht => huv ⟨hu trivial, hεv ?_⟩⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
  linarith

/-- **Levels.** Disjoint thickened annuli with rims on circles `{u} × S¹` of coordinates of the
boundary torus that wind around the core are vertical in a fibration of the solid torus in which
these circles are fibres. -/
theorem exists_fibredLevels : ∀ (n : ℕ) (c : Fin n → C((Circle × I) × ℝ, SolidTorus)),
    (∀ i, IsOpenEmbedding (c i)) → (∀ i j, i ≠ j → ∀ a b, c i (a, 0) ≠ c j (b, 0)) →
    ∀ Φ : Torus ≃ₜ Torus,
    ¬ (⟨fun z => (Φ.symm (1, z)).1, by fun_prop⟩ : C(Circle, Circle)).Nullhomotopic →
    (∀ i (e : I), e = 0 ∨ e = 1 → ∃ u, ∀ z, ∃ y : Torus,
      SolidTorus.boundaryMap y = c i ((z, e), 0) ∧ (Φ y).1 = u) →
    ∃ p q : ℤ, IsCoprime p q ∧ q ≠ 0 ∧ ∃ G : SolidTorus ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x y : Torus, fibredSolidTorus p q (G (SolidTorus.boundaryMap x))
        (G (SolidTorus.boundaryMap y)) ↔ (Φ x).1 = (Φ y).1) ∧
      ∀ i z z' r, fibredSolidTorus p q (G (c i ((z, r), 0))) (G (c i ((z', r), 0))) := by
  intro n
  induction n with
  | zero =>
    intro c _ _ Φ hΦ _
    let φ : Circle × Circle ≃ₜ Circle × Circle := Φ.symm.trans (Homeomorph.prodComm _ _)
    obtain ⟨p, q, hpq, hq, e, he⟩ := NormalSurfaces.TorusFamily.exists_fibredSolidTorus_of_boundary
      φ fun h0 => hΦ (by
        obtain ⟨y, hy⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h0
        exact ⟨y, hy⟩)
    refine ⟨p, q, hpq, hq, (Homeomorph.prodComm _ _).trans e, fun x y => ?_, fun i => i.elim0⟩
    have key : ∀ x : Torus, ((Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)).trans e)
        (SolidTorus.boundaryMap x) =
          e (SolidTorusExtension.circleToDisc (φ (Φ x)).1, (φ (Φ x)).2) := fun x => by
      simp only [φ, Homeomorph.trans_apply, Φ.symm_apply_apply]
      rfl
    rw [key, key]
    exact he (Φ x) (Φ y)
  | succ n ih =>
    intro c hc hdisj Φ hΦ hrim
    have hbdi : ∀ {x y : Torus}, SolidTorus.boundaryMap x = SolidTorus.boundaryMap y → x = y :=
      fun h => Prod.ext (congrArg Prod.fst h :)
        (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) h :))
    have hcore : ∀ i, ¬ (⟨fun z => (c i ((z, 0), 0)).1, by fun_prop⟩ :
        C(Circle, Circle)).Nullhomotopic := fun i => by
      obtain ⟨u, hu⟩ := hrim i 0 (Or.inl rfl)
      choose y hy hyu using hu
      have hyc : Continuous y := by
        have hval : ∀ z, y z = ((c i ((z, 0), 0)).1, ⟨(c i ((z, 0), 0)).2,
            mem_sphere_zero_iff_norm.2 (by rw [← hy]; exact Circle.norm_coe _)⟩) := fun z =>
          hbdi ((hy z).trans (Prod.ext rfl (Subtype.ext rfl)))
        rw [funext hval]
        fun_prop
      have h := not_nullhomotopic_fst_slice hΦ (l := ⟨y, hyc⟩) (fun a b hab => by
        have h2 : c i ((a, 0), 0) = c i ((b, 0), 0) := by
          rw [← hy, ← hy]
          exact congrArg _ hab
        exact congrArg (fun w => w.1.1) ((hc i).injective h2)) u hyu
      convert h using 2
      ext z
      exact congrArg (fun p : SolidTorus => (p.1 : ℂ)) (hy z).symm
    obtain ⟨i, d, W, w, hd, hside, hoff⟩ := exists_isAnnulusSide c hc
      (fun i hn => hcore i (hn.comp_right ContinuousMap.fst)) hdisj
    have hslice : ∀ b : Bool, ∃ u, ∀ z, (Φ (hside.endPoint b z 0)).1 = u := fun b => by
      obtain ⟨u, hu⟩ := hrim i (if b then 1 else 0) (by cases b <;> simp)
      refine ⟨u, fun z => ?_⟩
      obtain ⟨y, hy, hyu⟩ := hu z
      rw [← hyu, hbdi (x := hside.endPoint b z 0) (y := y)
        (by rw [hside.boundaryMap_endPoint, hd, hy])]
    choose u hu using hslice
    obtain ⟨Ψ, μ, ρ, hΨμ, hΨW, hΨ⟩ := hside.exists_levels_of_slices Φ u hu
    obtain ⟨f, hf, hfr, hf0, hfb, hfl⟩ := hside.exists_product Ψ μ hΨμ hΨW
    obtain ⟨B', hB'i, hB'r, hB'up, hB'low⟩ := hside.exists_oppositeParam Ψ μ hΨμ hΨW
    set mid : Set SolidTorus := range fun a => d (a, 0)
    set W' : Set SolidTorus := (W \ mid)ᶜ
    have hW'c : IsClosed W' := hside.opposite.isCompact.isClosed
    have hfW : ∀ x, f x ∈ W := fun x => hfr ▸ mem_range_self x
    have hmidW : ∀ a, d (a, 0) ∈ W := fun a => (hside.mem_iff a 0).2 le_rfl
    have hcov : range f ∪ W' = univ := eq_univ_of_forall fun x => by
      by_cases hx : x ∈ W
      · exact Or.inl (hfr.symm ▸ hx)
      · exact Or.inr fun h => hx h.1
    have hfB : ∀ a t, f (a, t) ∈ W' ↔ t = 0 := fun a t => by
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨b, hb⟩ := not_not.1 fun hm => h ⟨hfW _, hm⟩
        exact ((congrArg Prod.snd (hf.injective (((hf0 b).trans hb :) :))).symm :)
      · rintro rfl hm
        exact hm.2 ⟨a, (hf0 a).symm⟩
    have hdW' : ∀ a (t : ℝ), t ≤ 0 → d (a, t) ∈ W' := fun a t ht h => h.2 (by
      have h0 : 0 ≤ t := (hside.mem_iff a t).1 h.1
      exact ⟨a, by rw [le_antisymm ht h0]⟩)
    have hdW'' : ∀ a (t : ℝ), d (a, t) ∈ W' → t ≤ 0 := fun a t h => by
      by_contra ht
      refine h ⟨(hside.mem_iff a t).2 (le_of_not_ge ht), ?_⟩
      rintro ⟨b, hb⟩
      exact ht (congrArg Prod.snd (hside.isOpenEmbedding.injective hb)).ge
    -- a collar of the annulus on the other side, off the other annuli
    set others : Set SolidTorus := ⋃ j : Fin n, range fun a => c (i.succAbove j) (a, 0)
    have hothers : IsClosed others := isClosed_iUnion_of_finite fun j =>
      (isCompact_range (by fun_prop)).isClosed
    have hmidother : ∀ a, d (a, 0) ∉ others := fun a h => by
      obtain ⟨j, b, hb⟩ := mem_iUnion.1 h
      exact hoff _ (Fin.succAbove_ne i j) b (by
        rw [show c (i.succAbove j) (b, 0) = d (a, 0) from hb]
        exact hmidW a)
    obtain ⟨ε, hε, hεd⟩ := exists_pos_forall_abs_le (g := d) d.continuous hothers.isOpen_compl
      hmidother
    let e : (Circle × I) × I → SolidTorus := fun x => d (x.1, -(ε * x.2))
    have hei : Injective e := fun x y h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hside.isOpenEmbedding.injective h)
      exact Prod.ext e1 (Subtype.ext (mul_left_cancel₀ hε.ne' (neg_injective e2)))
    have hec : Continuous e := by fun_prop
    have he0 : ∀ a, e (a, 0) = f (a, 0) := fun a => by simp [e, hf0]
    have heabs : ∀ x, |-(ε * ((x : I) : ℝ))| ≤ ε := fun x => by
      rw [abs_neg, abs_mul, abs_of_pos hε, abs_of_nonneg x.2.1]
      exact mul_le_of_le_one_right hε.le x.2.2
    obtain ⟨H, hHf, -, hHid⟩ := exists_absorb hW'c hf hcov hfB
      (hec.isClosedEmbedding hei).isEmbedding he0
      (by rintro _ ⟨x, rfl⟩; exact hdW' _ _ (by nlinarith [x.2.2.1]))
      (hside.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const :
        IsOpen {x : (Circle × I) × ℝ | |x.2| < ε}))
      (fun a t ht => ⟨(a, -(ε * t)), (by
        show |-(ε * (t : ℝ))| < ε
        refine lt_of_le_of_ne (heabs t) fun he' => ht (Subtype.ext ?_)
        rw [abs_neg, abs_mul, abs_of_pos hε, abs_of_nonneg t.2.1] at he'
        exact mul_left_cancel₀ hε.ne' (he'.trans (mul_one ε).symm)), rfl⟩)
      (by
        rintro _ ⟨⟨⟨a, t⟩, ht, rfl⟩, hB⟩
        have ht0 := hdW'' a t hB
        refine ⟨(a, ⟨-t / ε, div_nonneg (neg_nonneg.2 ht0) hε.le, (div_le_one hε).2
          (neg_le.1 (abs_lt.1 (show |t| < ε from ht)).1.le)⟩), ?_⟩
        show d (a, -(ε * (-t / ε))) = d (a, t)
        rw [mul_div_cancel₀ _ hε.ne', neg_neg])
    -- the other annuli inside the part where nothing moves
    set U : Set SolidTorus := (W ∪ range e)ᶜ
    have hU : IsOpen U :=
      (hside.isCompact.isClosed.union (isCompact_range hec).isClosed).isOpen_compl
    have hHU : ∀ x ∈ U, (H x : SolidTorus) = x := fun x hx =>
      hHid x (fun h => hx (Or.inl (hfr ▸ h))) fun h => hx (Or.inr h)
    have hcU : ∀ (j : Fin n) a, c (i.succAbove j) (a, 0) ∈ U := fun j a h => by
      rcases h with h | ⟨x, hx⟩
      · exact hoff _ (Fin.succAbove_ne i j) a h
      · exact hεd x.1 (-(ε * x.2)) (heabs x.2) (mem_iUnion.2 ⟨j, a, hx.symm⟩)
    choose δ hδ hδU using fun j : Fin n =>
      exists_pos_forall_abs_le (c (i.succAbove j)).continuous hU (hcU j)
    let sq : ∀ j : Fin n, C((Circle × I) × ℝ, (Circle × I) × ℝ) := fun j =>
      ⟨fun x => (x.1, δ j / 2 * arctan x.2), by fun_prop⟩
    have hsq : ∀ j, IsOpenEmbedding (sq j) := fun j =>
      (IsOpenEmbedding.id (X := Circle × I)).prodMap
        ((Homeomorph.mulLeft₀ (δ j / 2) (half_pos (hδ j)).ne').isOpenEmbedding.comp
          (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
            tanOrderIso.symm.toHomeomorph.isOpenEmbedding))
    let c' : Fin n → C((Circle × I) × ℝ, SolidTorus) := fun j => (c (i.succAbove j)).comp (sq j)
    have hc'0 : ∀ j a, c' j (a, 0) = c (i.succAbove j) (a, 0) := fun j a => by simp [c', sq]
    -- coordinates on the boundary of the new solid torus
    obtain ⟨-, hW'b⟩ := hside.opposite.isTopologicalManifoldWithBoundary
    have hHb : ∀ x : SolidTorus, ‖(x.2 : ℂ)‖ = 1 ↔
        (∃ a, (H x : SolidTorus) = d (a, 0)) ∨ ‖((H x : SolidTorus).2 : ℂ)‖ = 1 := fun x => by
      rw [← mem_manifoldBoundary_solidTorus_iff,
        OpenPartialHomeomorph.mem_manifoldBoundary_iff H.toOpenPartialHomeomorph (mem_univ x)]
      refine (hW'b _).trans (or_congr ?_ Iff.rfl)
      simp
    have hB'W : ∀ x, B' x ∈ W' := fun x => (hB'r.le (mem_range_self x)).1
    have hγn : ∀ x, ‖((H.symm ⟨B' x, hB'W x⟩).2 : ℂ)‖ = 1 := fun x => by
      rw [hHb, H.apply_symm_apply]
      exact (hB'r.le (mem_range_self x)).2
    let γ₀ : Torus → Torus := fun x =>
      ((H.symm ⟨B' x, hB'W x⟩).1, ⟨(H.symm ⟨B' x, hB'W x⟩).2,
        mem_sphere_zero_iff_norm.2 (hγn x)⟩)
    have hγ₀c : Continuous γ₀ := by fun_prop
    have hγH : ∀ x, SolidTorus.boundaryMap (γ₀ x) = H.symm ⟨B' x, hB'W x⟩ := fun x =>
      Prod.ext rfl (Subtype.ext rfl)
    have hγi : Injective γ₀ := fun x y h => hB'i (congrArg Subtype.val
      (H.symm.injective ((hγH x).symm.trans ((congrArg _ h).trans (hγH y)))) :)
    have hγs : Surjective γ₀ := fun y => by
      obtain ⟨x, hx⟩ := hB'r.ge (show (H (SolidTorus.boundaryMap y) : SolidTorus) ∈
        {x | x ∈ W' ∧ ((∃ a, x = d (a, 0)) ∨ ‖(x.2 : ℂ)‖ = 1)} from
          ⟨(H _).2, (hHb _).1 (Circle.norm_coe _)⟩)
      refine ⟨x, hbdi ?_⟩
      rw [hγH, show (⟨B' x, hB'W x⟩ : W') = H (SolidTorus.boundaryMap y) from Subtype.ext hx,
        H.symm_apply_apply]
    let γ : Torus ≃ₜ Torus :=
      hγ₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ₀ ⟨hγi, hγs⟩)
    let Φ' : Torus ≃ₜ Torus := γ.symm.trans (Homeomorph.prodComm _ _)
    have hΦ'γ : ∀ x, (Φ' (γ₀ x)).1 = x.2 := fun x =>
      congrArg Prod.snd (γ.symm_apply_apply x)
    -- the outside part of the boundary
    have hlowpt : ∀ y : Torus, SolidTorus.boundaryMap y ∉ W → ∃ z, ((ρ (Φ y).1 : ℂ).im ≤ 0) ∧
        B' (z, ρ (Φ y).1) = SolidTorus.boundaryMap y := fun y hy => by
      obtain ⟨x, hx⟩ := hB'r.ge (show SolidTorus.boundaryMap y ∈
        {x | x ∈ W' ∧ ((∃ a, x = d (a, 0)) ∨ ‖(x.2 : ℂ)‖ = 1)} from
          ⟨fun h => hy h.1, Or.inr (Circle.norm_coe _)⟩)
      have hlo : (x.2 : ℂ).im ≤ 0 := le_of_not_gt fun hgt => by
        obtain ⟨s, hs⟩ := hB'up x.2 hgt.le
        exact hy (hx ▸ (hs x.1).symm ▸ hmidW _)
      obtain ⟨y', hy', hy'2⟩ := hB'low x.2 hlo x.1
      rw [hbdi (hy'.symm.trans hx), hΨ] at hy'2
      replace hy'2 : ρ (Φ y).1 = x.2 := hy'2
      exact ⟨x.1, hy'2.symm ▸ hlo, hy'2.symm ▸ hx⟩
    have hmidpt : ∀ s : I, ∃ v : Circle, ∀ z, B' (z, v) = d ((z, s), 0) := fun s => by
      obtain ⟨x, hx⟩ := hB'r.ge (show d ((1, s), 0) ∈
        {x | x ∈ W' ∧ ((∃ a, x = d (a, 0)) ∨ ‖(x.2 : ℂ)‖ = 1)} from
          ⟨hdW' _ _ le_rfl, Or.inl ⟨_, rfl⟩⟩)
      have hup : 0 ≤ (x.2 : ℂ).im := le_of_not_gt fun hlt => by
        obtain ⟨y', hy', hy'2⟩ := hB'low x.2 hlt.le x.1
        have := (hΨW y').1 (hy' ▸ hx.symm ▸ hmidW _)
        rw [hy'2] at this
        linarith
      obtain ⟨s', hs'⟩ := hB'up x.2 hup
      have e' := hside.isOpenEmbedding.injective ((hs' x.1).symm.trans hx)
      refine ⟨x.2, fun z => (hs' z).trans ?_⟩
      rw [show s' = s from congrArg (fun w => w.1.2) e']
    have hwind' : ¬ (⟨fun z => (Φ'.symm (1, z)).1, by fun_prop⟩ :
        C(Circle, Circle)).Nullhomotopic := fun hn => by
      obtain ⟨s, hs⟩ := hB'up 1 (by simp)
      have hval : ∀ z, (Φ'.symm (1, z)).1 = (f ((z, s), 1)).1 := fun z => by
        have hH : H (f ((z, s), 1)) = ⟨B' (z, 1), hB'W (z, 1)⟩ := Subtype.ext (by
          rw [hHf (z, s) 1 0 (by simp), he0, hf0]
          exact (hs z).symm)
        show (γ₀ (z, 1)).1 = _
        show (H.symm ⟨B' (z, 1), hB'W (z, 1)⟩).1 = _
        rw [← hH, H.symm_apply_apply]
      obtain ⟨y, hy⟩ := hn
      refine hcore i ⟨y, ContinuousMap.Homotopic.trans ⟨⟨⟨fun x => (f ((x.2, s * x.1), x.1)).1,
        continuous_fst.comp (hf.continuous.comp (by fun_prop))⟩, fun z => ?_, fun z => ?_⟩⟩ hy⟩
      · show (f ((z, s * 0), 0)).1 = _
        rw [mul_zero, hf0, hd]
        rfl
      · show (f ((z, s * 1), 1)).1 = (Φ'.symm (1, z)).1
        rw [mul_one, hval]
    obtain ⟨p, q, hpq, hq, G', hG'b, hG'l⟩ := ih c'
      (fun j => (hc _).comp (hsq j))
      (fun j k hjk a b => by
        rw [hc'0, hc'0]
        exact hdisj _ _ (fun h => hjk (Fin.succAbove_right_injective h)) a b)
      Φ' hwind' (fun j e' he' => by
        obtain ⟨u', hu'⟩ := hrim (i.succAbove j) e' he'
        refine ⟨ρ u', fun z => ?_⟩
        obtain ⟨y, hy, hyu⟩ := hu' z
        obtain ⟨z', -, hz'⟩ := hlowpt y
          (hy.symm ▸ fun h => hoff _ (Fin.succAbove_ne i j) _ h)
        refine ⟨γ₀ (z', ρ (Φ y).1), ?_, by rw [hΦ'γ, hyu]⟩
        rw [hc'0, hγH, H.symm_apply_eq]
        refine Subtype.ext ?_
        show B' _ = _
        rw [hHU _ (hcU j _), hz', hy])
    let G'' : W' ≃ₜ closedBall (0 : ℂ) 1 × Circle := H.symm.trans G'
    have hG''B : ∀ z z' v, fibredSolidTorus p q (G'' ⟨B' (z, v), hB'W _⟩)
        (G'' ⟨B' (z', v), hB'W _⟩) := fun z z' v => by
      simp only [G'', Homeomorph.trans_apply, ← hγH]
      rw [hG'b, hΦ'γ, hΦ'γ]
    -- a collar of fibres
    let A : C(Circle × I, closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun a => G'' ⟨d (a, 0), hdW' a 0 le_rfl⟩, by fun_prop⟩
    obtain ⟨E, hEe, hE0, hEl, hEb, hEo⟩ := exists_modelCollar hpq hq A
      (fun a b h => congrArg Prod.fst (hside.isOpenEmbedding.injective
        (congrArg Subtype.val (G''.injective h) :)))
      (fun a => (norm_fst_eq_one_iff G' (H.symm ⟨d (a, 0), hdW' a 0 le_rfl⟩)).2 ((hHb _).2 (by
        rw [H.apply_symm_apply]
        exact Or.inl ⟨a, rfl⟩)))
      (fun z z' r => by
        obtain ⟨v, hv⟩ := hmidpt r
        have := hG''B z z' v
        rwa [show (⟨B' (z, v), hB'W (z, v)⟩ : W') = ⟨d ((z, r), 0), hdW' _ _ le_rfl⟩ from
            Subtype.ext (hv z),
          show (⟨B' (z', v), hB'W (z', v)⟩ : W') = ⟨d ((z', r), 0), hdW' _ _ le_rfl⟩ from
            Subtype.ext (hv z')] at this)
    let E' : (Circle × I) × ℝ → SolidTorus := fun x =>
      G''.symm (E (x.1, projIcc 0 1 zero_le_one x.2))
    obtain ⟨s₁, hs₁, hs₁E⟩ := exists_pos_forall_abs_le (g := E')
      (continuous_subtype_val.comp (G''.symm.continuous.comp (hEe.continuous.comp (by fun_prop))))
      hothers.isOpen_compl fun a => by
        show (G''.symm (E (a, projIcc 0 1 zero_le_one 0)) : SolidTorus) ∈ othersᶜ
        rw [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hE0]
        show (G''.symm (G'' _) : SolidTorus) ∈ _
        rw [G''.symm_apply_apply]
        exact hmidother a
    obtain ⟨s₀, hs₀, hs₀1, hs₀s⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ s₁ :=
      ⟨min 1 s₁, lt_min one_pos hs₁, min_le_left _ _, min_le_right _ _⟩
    let sc : I → I := fun t =>
      ⟨s₀ * t, mul_nonneg hs₀.le t.2.1, mul_le_one₀ hs₀1 t.2.1 t.2.2⟩
    let e₂ : (Circle × I) × I → SolidTorus := fun x => G''.symm (E (x.1, sc x.2))
    have he₂i : Injective e₂ := fun x y h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hEe.injective (G''.symm.injective (Subtype.ext h)))
      exact Prod.ext e1 (Subtype.ext (mul_left_cancel₀ hs₀.ne' (congrArg Subtype.val e2 :)))
    have he₂c : Continuous e₂ :=
      continuous_subtype_val.comp (G''.symm.continuous.comp (hEe.continuous.comp (by fun_prop)))
    have hsc0 : sc 0 = 0 := Subtype.ext (mul_zero s₀)
    have he₂0 : ∀ a, e₂ (a, 0) = f (a, 0) := fun a => by
      show (G''.symm (E (a, sc 0)) : SolidTorus) = _
      rw [hsc0, hE0]
      show (G''.symm (G'' _) : SolidTorus) = _
      rw [G''.symm_apply_apply, hf0]
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1
      (G''.isOpen_preimage.2 (isOpen_image_lt hEe hEo hs₀1))
    obtain ⟨H₂, hH₂f, hH₂e, hH₂id⟩ := exists_absorb hW'c hf hcov hfB
      (he₂c.isClosedEmbedding he₂i).isEmbedding he₂0
      (by rintro _ ⟨x, rfl⟩; exact (G''.symm _).2) hO
      (fun a t ht => by
        refine hOeq.ge (show G''.symm (E (a, sc t)) ∈ _ from ⟨(a, sc t), ?_, ?_⟩)
        · show s₀ * (t : ℝ) < s₀
          exact mul_lt_of_lt_one_right hs₀ (lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h))
        · rw [G''.apply_symm_apply])
      (by
        rintro x ⟨hxO, hxW⟩
        obtain ⟨⟨a, t⟩, ht, hE⟩ := hOeq.le (show (⟨x, hxW⟩ : W') ∈ Subtype.val ⁻¹' O from hxO)
        refine ⟨(a, ⟨t / s₀, div_nonneg t.2.1 hs₀.le, (div_le_one hs₀).2 ht.le⟩), ?_⟩
        show (G''.symm (E (a, sc ⟨t / s₀, div_nonneg t.2.1 hs₀.le,
          (div_le_one hs₀).2 ht.le⟩)) : SolidTorus) = x
        have hsc : sc ⟨t / s₀, div_nonneg t.2.1 hs₀.le, (div_le_one hs₀).2 ht.le⟩ = t :=
          Subtype.ext (mul_div_cancel₀ _ hs₀.ne')
        rw [hsc, hE, G''.symm_apply_apply])
    let G := H₂.trans G''
    have hGf : ∀ a t, ∃ t' : I, G (f (a, t)) = E (a, t') ∧ (t' : ℝ) = s₀ * ((1 - t) / 2) :=
      fun a t => by
      let t₁ : I := ⟨(1 - t) / 2, by linarith [t.2.2], by linarith [t.2.1]⟩
      refine ⟨sc t₁, ?_, rfl⟩
      show G'' (H₂ (f (a, t))) = _
      rw [show H₂ (f (a, t)) = G''.symm (E (a, sc t₁)) from Subtype.ext (hH₂f a t t₁ rfl),
        G''.apply_symm_apply]
    have hGid : ∀ x, x ∉ range f → x ∉ range e₂ → ∀ hx : x ∈ W', G x = G'' ⟨x, hx⟩ :=
      fun x h1 h2 hx => congrArg G'' (Subtype.ext (hH₂id x h1 h2))
    have hsame : ∀ x y : Torus, (Φ x).1 = (Φ y).1 →
        fibredSolidTorus p q (G (SolidTorus.boundaryMap x)) (G (SolidTorus.boundaryMap y)) := by
      intro x y hxy
      have hρxy : (Ψ x).2 = (Ψ y).2 := by rw [hΨ, hΨ, hxy]
      by_cases hxW : SolidTorus.boundaryMap x ∈ W
      · have hyW : SolidTorus.boundaryMap y ∈ W := by rwa [hΨW, ← hρxy, ← hΨW]
        obtain ⟨⟨⟨z, r⟩, t⟩, hxf⟩ := hfr.ge hxW
        obtain ⟨⟨⟨z', r'⟩, t'⟩, hyf⟩ := hfr.ge hyW
        have hup : r = 0 ∨ r = 1 ∨ t = 1 :=
          (hfb _ _).1 (by rw [hxf]; exact Circle.norm_coe _)
        have hup' : r' = 0 ∨ r' = 1 ∨ t' = 1 :=
          (hfb _ _).1 (by rw [hyf]; exact Circle.norm_coe _)
        obtain ⟨x', hx', hx'2⟩ := hfl (z, r) t hup
        obtain ⟨y', hy', hy'2⟩ := hfl (z', r') t' hup'
        rw [← hbdi (hxf.symm.trans hx'), hρxy] at hx'2
        rw [← hbdi (hyf.symm.trans hy')] at hy'2
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hx'2.symm.trans hy'2)
        have hm0 : upperHeight (r, t) = upperHeight (r', t') := by
          have hπ := Real.pi_pos
          have h1 := upperHeight_mem (p := (r, t))
          have h2 := upperHeight_mem (p := (r', t'))
          have hm2 : upperHeight (r, t) = upperHeight (r', t') + m * 2 :=
            mul_left_cancel₀ hπ.ne' (by rw [hm]; ring)
          have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 :=
            ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          obtain rfl : m = 0 := by
            have h3 : -1 < m := by exact_mod_cast this.1
            have h4 : m < 1 := by exact_mod_cast this.2
            omega
          simpa using hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (injOn_upperHeight hup hup' hm0)
        rw [← hxf, ← hyf]
        obtain ⟨s, hs, hs'⟩ := hGf (z, r) t
        obtain ⟨s', hs₂, hs₂'⟩ := hGf (z', r) t
        rw [hs, hs₂, show s' = s from Subtype.ext (hs₂'.trans hs'.symm)]
        exact hEl _ _ _ _
      · have hyW : SolidTorus.boundaryMap y ∉ W := by rwa [hΨW, ← hρxy, ← hΨW]
        have hrel : ∀ x y : Torus, (Φ x).1 = (Φ y).1 → ∀ (hx : SolidTorus.boundaryMap x ∉ W)
            (hy : SolidTorus.boundaryMap y ∉ W), fibredSolidTorus p q
              (G'' ⟨SolidTorus.boundaryMap x, fun h => hx h.1⟩)
              (G'' ⟨SolidTorus.boundaryMap y, fun h => hy h.1⟩) := fun x y hxy hx hy => by
          obtain ⟨a, -, ha⟩ := hlowpt x hx
          obtain ⟨b, -, hb⟩ := hlowpt y hy
          rw [show (⟨SolidTorus.boundaryMap x, fun h => hx h.1⟩ : W') =
              ⟨B' (a, ρ (Φ x).1), hB'W _⟩ from Subtype.ext ha.symm,
            show (⟨SolidTorus.boundaryMap y, fun h => hy h.1⟩ : W') =
              ⟨B' (b, ρ (Φ x).1), hB'W _⟩ from Subtype.ext (by
                show SolidTorus.boundaryMap y = B' (b, ρ (Φ x).1)
                rw [hxy, hb])]
          exact hG''B a b _
        -- a fibre that meets the collar is a line of it
        have hline : ∀ x y : Torus, (Φ x).1 = (Φ y).1 → SolidTorus.boundaryMap x ∉ W →
            SolidTorus.boundaryMap y ∉ W → ∀ z r t, e₂ ((z, r), t) = SolidTorus.boundaryMap x →
              ∃ z', e₂ ((z', r), t) = SolidTorus.boundaryMap y := by
          intro x y hxy hx hy z r t he
          have h := hrel x y hxy hx hy
          rw [show (⟨SolidTorus.boundaryMap x, fun h => hx h.1⟩ : W') =
            G''.symm (E ((z, r), sc t)) from Subtype.ext he.symm, G''.apply_symm_apply] at h
          obtain ⟨z', hz'⟩ := exists_eq_of_fibred hpq (l := fun z => E ((z, r), sc t))
            (hEe.continuous.comp (by fun_prop)) (fun a b h => congrArg (fun w => w.1.1)
              (hEe.injective h)) (fun z => hEl 1 z r _) (Setoid.trans' _ (hEl 1 z r _) h)
          refine ⟨z', ?_⟩
          show (G''.symm (E ((z', r), sc t)) : SolidTorus) = _
          rw [hz', G''.symm_apply_apply]
        have hnf : ∀ x, x ∉ W → x ∉ range f := fun x hx h => hx (hfr ▸ h)
        by_cases hxe : SolidTorus.boundaryMap x ∈ range e₂
        · obtain ⟨⟨⟨z, r⟩, t⟩, hxe⟩ := hxe
          obtain ⟨z', hz'⟩ := hline x y hxy hxW hyW z r t hxe
          rw [← hxe, ← hz']
          let t₂ : I := ⟨(1 + t) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
          have hpush : ∀ a, G (e₂ (a, t)) = E (a, sc t₂) := fun a => by
            show G'' (H₂ (e₂ (a, t))) = _
            rw [show H₂ (e₂ (a, t)) = G''.symm (E (a, sc t₂)) from
              Subtype.ext (hH₂e a t t₂ rfl), G''.apply_symm_apply]
          rw [hpush, hpush]
          exact hEl _ _ _ _
        · have hye : SolidTorus.boundaryMap y ∉ range e₂ := fun ⟨⟨⟨z, r⟩, t⟩, h⟩ => hxe (by
            obtain ⟨z', hz'⟩ := hline y x hxy.symm hyW hxW z r t h
            exact ⟨_, hz'⟩)
          rw [hGid _ (hnf _ hxW) hxe fun h => hxW h.1, hGid _ (hnf _ hyW) hye fun h => hyW h.1]
          exact hrel x y hxy hxW hyW
    refine ⟨p, q, hpq, hq, G, fun x y => ⟨fun h => ?_, hsame x y⟩, fun j z z' r => ?_⟩
    · -- a whole fibre goes onto a fibre
      let l : Circle → closedBall (0 : ℂ) 1 × Circle := fun v =>
        G (SolidTorus.boundaryMap (Φ.symm ((Φ x).1, v)))
      have hbd : Continuous SolidTorus.boundaryMap := by
        unfold SolidTorus.boundaryMap
        fun_prop
      have hl : ∀ v, fibredSolidTorus p q (G (SolidTorus.boundaryMap x)) (l v) := fun v =>
        hsame _ _ (by rw [Φ.apply_symm_apply])
      obtain ⟨v, hv⟩ := exists_eq_of_fibred hpq (l := l)
        (G.continuous.comp (hbd.comp (by fun_prop)))
        (fun a b h => congrArg Prod.snd (Φ.symm.injective (hbdi (G.injective h))))
        (fun v => Setoid.trans' _ (Setoid.symm' _ (hl 1)) (hl v))
        (Setoid.trans' _ (Setoid.symm' _ (hl 1)) h)
      rw [← hbdi (G.injective hv), Φ.apply_symm_apply]
    · rcases eq_or_ne j i with rfl | hj
      · rw [← hd, ← hd, ← hf0, ← hf0]
        obtain ⟨s, hs, hs'⟩ := hGf (z, r) 0
        obtain ⟨s', hs₂, hs₂'⟩ := hGf (z', r) 0
        rw [hs, hs₂, show s' = s from Subtype.ext (hs₂'.trans hs'.symm)]
        exact hEl _ _ _ _
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        have hfix : ∀ a, G (c (i.succAbove j) (a, 0)) = G' (c' j (a, 0)) := fun a => by
          have hnW : c (i.succAbove j) (a, 0) ∉ W := hoff _ (Fin.succAbove_ne i j) a
          rw [hGid _ (fun h => hnW (hfr ▸ h)) (fun ⟨x, hx⟩ => ?_) fun h => hnW h.1]
          · show G' (H.symm _) = _
            rw [hc'0]
            congr 1
            rw [H.symm_apply_eq]
            exact Subtype.ext (hHU _ (hcU j a)).symm
          · refine hs₁E x.1 (sc x.2) ?_ (mem_iUnion.2 ⟨j, a, ?_⟩)
            · rw [abs_of_nonneg (sc x.2).2.1]
              exact (mul_le_of_le_one_right hs₀.le x.2.2.2).trans hs₀s
            · show _ = (G''.symm (E (x.1, projIcc 0 1 zero_le_one (sc x.2 : ℝ))) : SolidTorus)
              rw [projIcc_val]
              exact hx.symm
        rw [hfix, hfix]
        exact hG'l j z z' r

end Manifold3.SeifertIsotopy

end
