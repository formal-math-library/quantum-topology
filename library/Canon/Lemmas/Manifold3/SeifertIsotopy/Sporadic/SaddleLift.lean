/-
The homotopy of a chord beside a band, lifted to the cover.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EmbeddedPath

/-!
# Saddle paths in the cover

A square in the closure of a side whose points are in the side or on the inner part of the band
lifts to the cover, starting from the lift of a path of the strip on one edge. For the chord at a
saddle this gives a path between the beginnings of two arcs in the closure of the trace, homotopic
to the lift of the path of the band through the saddle.

## Main results

* `Manifold3.SeifertIsotopy.IsStripSide.exists_squareLift`
* `Manifold3.SeifertIsotopy.IsStripSide.exists_saddleLift`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- A family of paths between two fixed paths is continuous. -/
theorem continuous_trans_trans {ι Y : Type*} [TopologicalSpace ι] [TopologicalSpace Y]
    {a b c d : Y} (p : Path a b) (X : ι → Path b c) (q : Path c d) (hX : Continuous ↿X) :
    Continuous fun x : ι × I => ((p.trans (X x.1)).trans q) x.2 :=
  Path.trans_continuous_family _ (Path.trans_continuous_family (fun _ => p)
    (p.continuous.comp continuous_snd) X hX) (fun _ => q) (q.continuous.comp continuous_snd)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {U : Set M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t₀ : ℤ}

namespace IsStripSide

variable (hS : IsStripSide a U Φ ψ δ q t₀) (B : IsBandMap γ α a)
  (hband : Disjoint U (a '' strip))
include hS B hband

/-- **A square of a side lifted**, from the lift of a path inside the strip. -/
theorem exists_squareLift (H : C(I × I, M)) {zl zr : ℝ × ℝ} (z : Path zl zr)
    (hz : ∀ s, |(z s).1| < 1) (hone : ∀ s, H (1, s) = a (z s))
    (hends : ∀ r, H (r, 0) = a zl ∧ H (r, 1) = a zr)
    (hor : ∀ r s, H (r, s) ∈ U ∨ H (r, s) = a (z s)) :
    ∃ X : C(I × I, Cover), (∀ p, Φ (coverMap (X p)) = H p) ∧ (∀ s, X (1, s) = ψ (z s)) ∧
      (∀ r, X (r, 0) = ψ zl ∧ X (r, 1) = ψ zr) ∧
      ∀ p, H p ∈ U → coverMap (X p) ∈ openSolidTorus := by
  classical
  have huniq : ∀ x : ℝ × ℝ, |x.1| < 1 → ∀ w, Φ w = a x → w = coverMap (ψ x) := fun x hx w hw => by
    have hxs : x ∈ strip := hx.le
    have hwo : w ∉ openSolidTorus := fun ho => disjoint_left.1 hband
      (hw ▸ hS.image_eq ▸ mem_image_of_mem Φ ho) (mem_image_of_mem a hxs)
    obtain ⟨x', hx', rfl⟩ := hS.surj w hwo
    obtain ⟨k, rfl⟩ := eq_add_int_of_eq B hx hx' ((hS.lift x' hx').symm.trans hw)
    exact hS.coverMap_add_int _ k
  have hpre : ∀ p, ∃ w, Φ w = H p ∧ (∀ w', Φ w' = H p → w' = w) ∧
      (H p ∈ U → w ∈ openSolidTorus) := by
    rintro ⟨r, s⟩
    rcases hor r s with hU | hb
    · obtain ⟨w, hw, hws⟩ := hS.image_eq.ge hU
      refine ⟨w, hws, fun w' hw' => ?_, fun _ => hw⟩
      have hw'o : w' ∈ openSolidTorus := by_contra fun hh => hS.boundary_notMem _ hh (hw' ▸ hU)
      exact congrArg Subtype.val (hS.isOpenEmbedding.injective
        (a₁ := ⟨w', hw'o⟩) (a₂ := ⟨w, hw⟩) (hw'.trans hws.symm))
    · refine ⟨coverMap (ψ (z s)), (hS.lift _ (hz s).le).trans hb.symm,
        fun w' hw' => huniq _ (hz s) w' (hw'.trans hb), fun hU => ?_⟩
      exact absurd (hb ▸ mem_image_of_mem a (show z s ∈ strip from (hz s).le))
        (disjoint_left.1 hband hU)
  choose w hw hwuniq hwo using hpre
  have hwc : Continuous w := by
    refine continuous_iff_isClosed.2 fun A hA => ?_
    rw [show w ⁻¹' A = H ⁻¹' (Φ '' A) from ext fun p =>
      ⟨fun hp => ⟨w p, hp, hw p⟩, fun ⟨x, hx, hxp⟩ => show w p ∈ A from hwuniq p x hxp ▸ hx⟩]
    exact ((hA.isCompact.image Φ.continuous).isClosed).preimage H.continuous
  have hw1 : ∀ s, w (1, s) = coverMap (ψ (z s)) := fun s =>
    (hwuniq _ _ ((hS.lift _ (hz s).le).trans (hone s).symm)).symm
  let K : C(I × I, Circle) := ⟨fun p => (w (σ p.1, p.2)).1, (hwc.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).fst⟩
  let f : C(I, ℝ) := ⟨fun s => (ψ (z s)).1, (ψ.continuous.comp z.continuous).fst⟩
  have hK0 : ∀ s, K (0, s) = Circle.exp (f s) := fun s => by
    show (w (σ 0, s)).1 = _
    rw [unitInterval.symm_zero, hw1]
    rfl
  set L := Circle.isCoveringMap_exp.liftHomotopy K f hK0
  have hLK : ∀ p, Circle.exp (L p) = K p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K f hK0)
  have hL0 : ∀ s, L (0, s) = f s := fun s => Circle.isCoveringMap_exp.liftHomotopy_zero K f hK0 s
  let X : C(I × I, Cover) := ⟨fun p => (L (σ p.1, p.2), (w p).2), (L.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).prodMk hwc.snd⟩
  have hXw : ∀ p, coverMap (X p) = w p := fun p => Prod.ext (by
    show Circle.exp (L (σ p.1, p.2)) = _
    rw [hLK]
    show (w (σ (σ p.1), p.2)).1 = _
    rw [unitInterval.symm_symm]) rfl
  have hX1 : ∀ s, X (1, s) = ψ (z s) := fun s => Prod.ext
    (by show L (σ 1, s) = _; rw [unitInterval.symm_one]; exact hL0 s)
    (by show (w (1, s)).2 = _; rw [hw1]; rfl)
  refine ⟨X, fun p => by rw [hXw]; exact hw p, hX1, fun r => ?_, fun p hp => hXw p ▸ hwo p hp⟩
  have hconst : ∀ s, (s = 0 ∨ s = 1) → X (r, s) = X (1, s) := fun s hs => by
    have hws : ∀ r', w (r', s) = w (1, s) := fun r' => hwuniq _ _ (by
      rw [hw]
      rcases hs with rfl | rfl
      exacts [(hends r').1.trans (hends 1).1.symm, (hends r').2.trans (hends 1).2.symm])
    refine Prod.ext ?_ (congrArg Prod.snd (hws r) : (w (r, s)).2 = (w (1, s)).2)
    exact Circle.isCoveringMap_exp.const_of_comp
      (X.continuous.comp (continuous_id.prodMk continuous_const)).fst
      (fun r₁ r₂ => by
        show (coverMap (X (r₁, s))).1 = (coverMap (X (r₂, s))).1
        rw [hXw, hXw, hws r₁, hws r₂]) r 1
  exact ⟨(hconst 0 (Or.inl rfl)).trans ((hX1 0).trans (congrArg ψ z.source)),
    (hconst 1 (Or.inr rfl)).trans ((hX1 1).trans (congrArg ψ z.target))⟩

/-- **The path at a saddle in the cover**, between the beginnings of the arcs `l` and `l'` of a
level: the pieces of the arcs and the lifted chord, and a homotopy of it to the lift of the path
`ζ` of the strip. -/
theorem exists_saddleLift {n : ℕ} {h : M → ℝ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ}
    {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = t}}
    {c : ZMod n → C(I, {y : M // h y = t})} (G : IsBandGraph γ a h t τ θ θ' w P c)
    {l l' : ℤ} {s₁ s₂ : I} (h₁ : 0 < s₁) (h₁' : s₁ < 1) (h₂ : 0 < s₂) (h₂' : s₂ < 1)
    (z : Path (w l (2 * (s₁ : ℝ) - 1)) (w l' (2 * (s₂ : ℝ) - 1))) (hz : ∀ s, |(z s).1| < 1)
    (H : C(I × I, M)) (hzero : ∀ s, h (H (0, s)) = t)
    (hU : ∀ s, 0 < s → s < 1 → H (0, s) ∈ U)
    (hone : ∀ s, H (1, s) = a (z s))
    (hends : ∀ r, H (r, 0) = a (w l (2 * (s₁ : ℝ) - 1)) ∧ H (r, 1) = a (w l' (2 * (s₂ : ℝ) - 1)))
    (hor : ∀ r s, H (r, s) ∈ U ∨ H (r, s) = a (z s)) :
    ∃ (C : Path (liftArc ψ G.family.arc l 0) (liftArc ψ G.family.arc l' 0))
      (ζ : Path ((-1, θ l) : ℝ × ℝ) (-1, θ l')) (F : C(I × I, Cover)),
      (∀ s, C s ∈ sideTrace (⟨Subtype.val, continuous_subtype_val⟩ : C({y : M // h y = t}, M)) Φ ∨
        ∃ i m s', C s = shift i (liftArc ψ G.family.arc m s')) ∧
      (∀ s, F (0, s) = C s) ∧ (∀ s, F (1, s) = ψ (ζ s)) ∧
      (∀ r, F (r, 0) = liftArc ψ G.family.arc l 0 ∧ F (r, 1) = liftArc ψ G.family.arc l' 0) ∧
      (∀ s, ζ s = (((curveSegment ⟨fun s : I => w l (2 * (s : ℝ) - 1),
          (G.family.arc l).smooth.continuous.comp (by fun_prop)⟩ 0 s₁).trans z).trans
        (curveSegment ⟨fun s : I => w l' (2 * (s : ℝ) - 1),
          (G.family.arc l').smooth.continuous.comp (by fun_prop)⟩ s₂ 0)) s) ∧
      (∀ s, 0 < s → s < 1 → |(ζ s).1| < 1) ∧
      ∀ r s, (∃ p, Φ (coverMap (F (r, s))) = H p) ∨
        ∃ m, ∃ y ∈ Icc (-1 : ℝ) 1, Φ (coverMap (F (r, s))) = a (w m y) ∧
          (0 < s → s < 1 → y ∈ Ioo (-1 : ℝ) 1) := by
  obtain ⟨X, hX, hX1, hXe, hXo⟩ := hS.exists_squareLift B hband H z hz hone hends hor
  let A : ℤ → C(I, ℝ × ℝ) := fun m => ⟨fun s : I => w m (2 * (s : ℝ) - 1),
    (G.family.arc m).smooth.continuous.comp (by fun_prop)⟩
  have hA0 : ∀ m, A m 0 = (-1, θ m) := fun m => by
    show w m _ = _
    rw [Icc.coe_zero, mul_zero, zero_sub, G.family.left]
  let ζ : Path ((-1, θ l) : ℝ × ℝ) (-1, θ l') :=
    (((curveSegment (A l) 0 s₁).trans z).trans (curveSegment (A l') s₂ 0)).cast
      (hA0 l).symm (hA0 l').symm
  let Xr : ∀ r, Path (liftArc ψ G.family.arc l s₁) (liftArc ψ G.family.arc l' s₂) := fun r =>
    ⟨⟨fun s => X (r, s), by fun_prop⟩, (hXe r).1, (hXe r).2⟩
  let Fr : ∀ r, Path (liftArc ψ G.family.arc l 0) (liftArc ψ G.family.arc l' 0) := fun r =>
    ((curveSegment (liftArc ψ G.family.arc l) 0 s₁).trans (Xr r)).trans
      (curveSegment (liftArc ψ G.family.arc l') s₂ 0)
  have hF : Continuous fun p : I × I => Fr p.1 p.2 :=
    continuous_trans_trans _ Xr _ X.continuous
  refine ⟨Fr 0, ζ, ⟨fun p => Fr p.1 p.2, hF⟩, fun s => ?_, fun s => rfl, fun s => ?_,
    fun r => ⟨(Fr r).source, (Fr r).target⟩, fun s => rfl, fun s hs0 hs1 => ?_, fun r s => ?_⟩
  · simp only [Fr, Path.trans_apply]
    split_ifs with e1 e2
    · exact Or.inr ⟨0, l, _, (shift_zero _).symm⟩
    · set u : I := ⟨2 * (2 * (s : ℝ)) - 1, _⟩
      rcases eq_or_ne u 0 with h0 | h0
      · rw [h0, (Xr 0).source]
        exact Or.inr ⟨0, l, _, (shift_zero _).symm⟩
      rcases eq_or_ne u 1 with h1 | h1
      · rw [h1, (Xr 0).target]
        exact Or.inr ⟨0, l', _, (shift_zero _).symm⟩
      have hu : H (0, u) ∈ U :=
        hU u (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1)
      exact Or.inl ⟨hXo _ hu, ⟨H (0, u), hzero u⟩, (hX _).symm⟩
    · exact Or.inr ⟨0, l', _, (shift_zero _).symm⟩
  · show Fr 1 s = ψ (ζ s)
    simp only [Fr, ζ, Path.cast_coe, Path.trans_apply]
    split_ifs
    · rfl
    · exact hX1 _
    · rfl
  · have hs0' : (0 : ℝ) < s := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    have ha : (0 : ℝ) < s₁ := h₁
    have ha' : (s₁ : ℝ) < 1 := h₁'
    have hb : (0 : ℝ) < s₂ := h₂
    have hb' : (s₂ : ℝ) < 1 := h₂'
    simp only [ζ, Path.cast_coe, Path.trans_apply]
    split_ifs with e1 e2
    · refine (G.family.arc l).inside _ ?_
      simp only [Icc.coe_zero, mul_zero, zero_add]
      constructor <;> nlinarith
    · exact hz _
    · refine (G.family.arc l').inside _ ?_
      simp only [Icc.coe_zero, mul_zero, add_zero]
      constructor <;> nlinarith [not_le.1 e1]
  · simp only [ContinuousMap.coe_mk, Fr, Path.trans_apply]
    split_ifs with e1 e2
    · refine Or.inr ⟨l, _, time_mem _, hS.lift _ (G.mem_strip l _), fun hs0 hs1 => ?_⟩
      have hs0' : (0 : ℝ) < s := hs0
      have ha : (0 : ℝ) < s₁ := h₁
      have ha' : (s₁ : ℝ) < 1 := h₁'
      simp only [Icc.coe_zero, mul_zero, zero_add]
      constructor <;> nlinarith
    · exact Or.inl ⟨_, hX _⟩
    · refine Or.inr ⟨l', _, time_mem _, hS.lift _ (G.mem_strip l' _), fun hs0 hs1 => ?_⟩
      have hs1' : (s : ℝ) < 1 := hs1
      have hb : (0 : ℝ) < s₂ := h₂
      have hb' : (s₂ : ℝ) < 1 := h₂'
      simp only [Icc.coe_zero, mul_zero, add_zero]
      constructor <;> nlinarith [not_le.1 e1]

end IsStripSide

end Manifold3.SeifertIsotopy

end
