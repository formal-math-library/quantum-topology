/-
Pushed arcs and their classes carried between two spanning levels.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ArcClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPushChange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandRoute

/-!
# Transfer between spanning levels

Two spanning levels with aligned crossings are joined by segments of the left edge. When paths of
the band between the levels with the same ends have homotopic pushes, the pushes of these segments
conjugate the arcs and runs of one level to those of the other. They carry classes of arcs between
the corners of one level to classes between those of the other, with lifts that turn as much, and
classes for the opposite height are classes for the height.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.exists_levelTransfer`
* `Manifold3.SeifertIsotopy.IsBandPushed.IsArcClass.conj`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_lift_conj`
* `Manifold3.SeifertIsotopy.IsBandPushed.IsArcClass.of_neg`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {U : Set M}
  {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t₀ : ℤ} {c c' d d' t ta tb : ℝ}
  {η : I}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A copy on an edge of a point of the left edge moves the whole left edge to that edge. -/
theorem IsStripSide.exists_edge_translation (hS : IsStripSide a U Φ ψ δ q t₀) {z : ℝ × ℝ} {x₀ : ℝ}
    (hz : |z.1| = 1) (he : coverMap (ψ (-1, x₀)) = coverMap (ψ z)) :
    ∃ r : ℝ, z.2 = x₀ + r ∧ ∀ x, coverMap (ψ (z.1, x + r)) = coverMap (ψ (-1, x)) := by
  have hseam : ∀ x, coverMap (ψ (1, x)) = coverMap (ψ (-1, x + δ)) := fun x => by
    rw [hS.seam, coverMap_shift]
  rcases (abs_eq zero_le_one).1 hz with h1 | h1
  · rw [show z = (1, z.2) from Prod.ext h1 rfl, hseam] at he
    obtain ⟨k, hk⟩ := hS.injective _ _ he
    refine ⟨k - δ, by linarith, fun x => ?_⟩
    rw [h1, hseam, show x + (↑k - δ) + δ = x + k by ring]
    simpa using hS.coverMap_add_int (-1, x) k
  · rw [show z = (-1, z.2) from Prod.ext h1 rfl] at he
    obtain ⟨k, hk⟩ := hS.injective _ _ he
    refine ⟨k, hk, fun x => ?_⟩
    rw [h1]
    simpa using hS.coverMap_add_int (-1, x) k

namespace IsBandPushed

variable {hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of the strip over a point of the domain in the solid torus is in the domain. -/
theorem mem_bandDomain_of_coverMap_eq (hS : IsStripSide a U Φ ψ δ q t₀) {z w : ℝ × ℝ}
    (hz : z ∈ bandDomain (h ∘ a) c' d') (hw : |w.1| ≤ 1)
    (he : coverMap (ψ w) = coverMap (ψ z)) : w ∈ bandDomain (h ∘ a) c' d' :=
  ⟨hw, show h (a w) ∈ Icc c' d' by rw [← hS.lift w hw, he, hS.lift z hz.1]; exact hz.2⟩

/-- **A join continued back along the left edge** is a join. -/
theorem IsEdgeJoin.trans_left (hS : IsStripSide a U Φ ψ δ q t₀)
    {za zb z : ↥(bandDomain (h ∘ a) c' d')}
    {K : Path.Homotopic.Quotient (hp.push zb) (hp.push z)} (hK : hp.IsEdgeJoin zb z K)
    (A : Path za zb) (hA : ∀ s, ((A s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = -1) :
    hp.IsEdgeJoin za z ((Path.Homotopic.Quotient.mk (A.map hp.push.continuous)).trans K) := by
  obtain ⟨z', Y, he, hz, hY, rfl⟩ := hK
  have h1 : (z' : ℝ × ℝ).1 = (z : ℝ × ℝ).1 := by simpa using hY 0
  have hb : (zb : ℝ × ℝ) = (-1, (zb : ℝ × ℝ).2) :=
    Prod.ext (by simpa using hA 1) rfl
  have he' := he
  rw [hb] at he'
  obtain ⟨r, hr, hcopy⟩ := hS.exists_edge_translation (z := (z' : ℝ × ℝ)) (by rw [h1, hz]) he'
  have hcv : ∀ s, coverMap (ψ ((z' : ℝ × ℝ).1, (A s : ℝ × ℝ).2 + r)) =
      coverMap (ψ (A s : ℝ × ℝ)) := fun s =>
    (hcopy _).trans (congrArg (fun v => coverMap (ψ v)) (Prod.ext (hA s).symm rfl))
  have hmem : ∀ s, ((z' : ℝ × ℝ).1, (A s : ℝ × ℝ).2 + r) ∈ bandDomain (h ∘ a) c' d' := fun s =>
    mem_bandDomain_of_coverMap_eq hS (A s).2 (by rw [h1, hz]) (hcv s)
  let z'' : ↥(bandDomain (h ∘ a) c' d') := ⟨((z' : ℝ × ℝ).1, (za : ℝ × ℝ).2 + r), by
    simpa using hmem 0⟩
  let A' : Path z'' z' := ⟨⟨fun s => ⟨((z' : ℝ × ℝ).1, (A s : ℝ × ℝ).2 + r), hmem s⟩,
    (continuous_const.prodMk ((continuous_subtype_val.comp A.continuous).snd.add
      continuous_const)).subtype_mk _⟩, Subtype.ext (by simp [z'']),
    Subtype.ext (Prod.ext rfl (by simpa using hr.symm))⟩
  have he'' : coverMap (ψ (za : ℝ × ℝ)) = coverMap (ψ (z'' : ℝ × ℝ)) := by
    simpa [z''] using (hcv 0).symm
  refine ⟨z'', A'.trans Y, he'', hz, fun s => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    exacts [h1, hY _]
  · rw [← Path.Homotopic.Quotient.mk_trans]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
    simp only [Path.trans_apply, Path.map_coe, Path.cast_coe, comp_apply]
    split_ifs
    exacts [hp.push_congr (hcv _).symm, rfl]

/-- **Classes between the corners of one level are conjugate to classes between those of
another**, by the pushes of paths of the left edge between the corners. -/
theorem IsArcClass.conj (hS : IsStripSide a U Φ ψ δ q t₀) {w : ℝ → ℝ × ℝ}
    {za za' zb zb' : ↥(bandDomain (h ∘ a) c' d')}
    {C : Path.Homotopic.Quotient (hp.push zb) (hp.push zb')} (hC : hp.IsArcClass w zb zb' C)
    (A : Path za zb) (hA : ∀ s, ((A s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = -1)
    (A' : Path za' zb') (hA' : ∀ s, ((A' s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = -1) :
    hp.IsArcClass w za za' ((Path.Homotopic.Quotient.mk (A.map hp.push.continuous)).trans
      (C.trans (Path.Homotopic.Quotient.mk (A'.map hp.push.continuous)).symm)) := by
  obtain ⟨x, x', W, K, K', hW, hK, hK', rfl⟩ := hC
  refine ⟨x, x', W, _, _, hW, hK.trans_left hS A hA, hK'.trans_left hS A' hA', ?_⟩
  induction K using Path.Homotopic.Quotient.ind with | mk p =>
  induction K' using Path.Homotopic.Quotient.ind with | mk p' =>
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

variable (hp)
include hp

/-- **Conjugated lifts turn as much.** A path of pushes with a lift between copies of two corners,
conjugated by paths of the band between corners, has a lift between the copies of the new
corners moved by the same translations. -/
theorem exists_lift_conj {za za' zb zb' : ↥(bandDomain (h ∘ a) c' d')} (A : Path za zb)
    (A' : Path za' zb') (p : Path (hp.push zb) (hp.push zb')) (Z : C(I, Cover))
    (hZ : ∀ s, Z s ∈ pushDomain h Φ c d η)
    (hpZ : ∀ s, ((p s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Z s)) {u z : ℤ}
    (h0 : Z 0 = shift u (ψ (zb : ℝ × ℝ))) (h1 : Z 1 = shift z (ψ (zb' : ℝ × ℝ))) :
    ∃ Z' : C(I, Cover), (∀ s, Z' s ∈ pushDomain h Φ c d η) ∧
      Z' 0 = shift u (ψ (za : ℝ × ℝ)) ∧ Z' 1 = shift z (ψ (za' : ℝ × ℝ)) ∧
      ∀ s, (((((A.map hp.push.continuous).trans
        (p.trans (A'.map hp.push.continuous).symm)) s : LevelOff h γ t) :
          {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Z' s) := by
  have hc : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (B : Path x y) (k : ℤ),
      Continuous fun s : I => shift k (ψ (B s : ℝ × ℝ)) := fun B k =>
    (shift k).continuous.comp (ψ.continuous.comp (continuous_subtype_val.comp B.continuous))
  let L : Path (shift u (ψ (za : ℝ × ℝ))) (shift u (ψ (zb : ℝ × ℝ))) :=
    ⟨⟨_, hc A u⟩, by simp, by simp⟩
  let L' : Path (shift z (ψ (za' : ℝ × ℝ))) (shift z (ψ (zb' : ℝ × ℝ))) :=
    ⟨⟨_, hc A' z⟩, by simp, by simp⟩
  let Zp : Path (shift u (ψ (zb : ℝ × ℝ))) (shift z (ψ (zb' : ℝ × ℝ))) := ⟨Z, h0, h1⟩
  set P := L.trans (Zp.trans L'.symm)
  have hband : ∀ (k : ℤ) (x : ↥(bandDomain (h ∘ a) c' d')),
      shift k (ψ (x : ℝ × ℝ)) ∈ pushDomain h Φ c d η ∧
      ((hp.push x : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (shift k (ψ (x : ℝ × ℝ))) :=
    fun k x => ⟨shift_mem_pushDomain_iff.2 (hp.height x x.2),
      (congrArg (levelProj h Θ t) (pushPoint_shift Φ η k _)).symm⟩
  have hmem : ∀ s, P s ∈ pushDomain h Φ c d η ∧
      (((((A.map hp.push.continuous).trans
        (p.trans (A'.map hp.push.continuous).symm)) s : LevelOff h γ t) :
          {y : M // h y = t}) : M) = pushProj h Θ t Φ η (P s) := fun s => by
    simp only [P, Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [hband u (A _), ⟨hZ _, hpZ _⟩, hband z (A' _)]
  exact ⟨P.toContinuousMap, fun s => (hmem s).1, P.source, P.target, fun s => (hmem s).2⟩

variable {n : ℕ} {τ e : ℤ} {θ θ' φ φ' : ℤ → ℝ} {w v : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}
  {Q : Finset {y : M // h y = tb}} {dd : ZMod n → C(I, {y : M // h y = tb})}

/-- **The transfer between two spanning levels with aligned crossings.** The pushes `K` of the
segments of the left edge between the crossings are periodic and conjugate arcs and runs. -/
theorem exists_levelTransfer (hS : IsStripSide a U Φ ψ δ q t₀)
    (G : IsBandGraph γ a h ta τ θ θ' w P cc) (he : ∀ i, θ' i + δ = θ (i + e))
    (G' : IsBandGraph γ a h tb τ φ φ' v Q dd) (he' : ∀ i, φ' i + δ = φ (i + e))
    (hta : ta ∈ Icc c' d') (htb : tb ∈ Icc c' d')
    (hal : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb)
    (htr : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous)) :
    ∃ K : ∀ i, Path.Homotopic.Quotient ((hp.isPushed hS G he hta).base i)
        ((hp.isPushed hS G' he' htb).base i),
      (∀ i (x y : ↥(bandDomain (h ∘ a) c' d')), (x : ℝ × ℝ) = (-1, θ i) →
        (y : ℝ × ℝ) = (-1, φ i) → ∃ A : Path x y,
          (∀ s, ((A s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = -1) ∧ ∃ e₀ e₁,
            K i = (Path.Homotopic.Quotient.mk (A.map hp.push.continuous)).cast e₀ e₁) ∧
      (∀ i k : ℤ, ∀ e₀ e₁, (K (i + k * n)).cast e₀ e₁ = K i) ∧
      (∀ l, Path.Homotopic.Quotient.mk ((hp.isPushed hS G' he' htb).arc l) = ((K l).symm.trans
        (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc l))).trans (K (l + (τ + e)))) ∧
      ∀ (l : ℤ) (k : ℕ), Path.Homotopic.Quotient.mk ((hp.isPushed hS G' he' htb).run l k) =
        ((K l).symm.trans (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).run l k))).trans
          (K (l + k * (τ + e))) := by
  set pa := hp.isPushed hS G he hta
  set pb := hp.isPushed hS G' he' htb
  have hsub : uIcc ta tb ⊆ Icc c' d' := uIcc_subset_Icc hta htb
  let x : ℤ → I → ℝ := fun i s => (1 - (s : ℝ)) * θ i + s * φ i
  have hx : ∀ i s, x i s ∈ uIcc (θ i) (φ i) := fun i s =>
    (convex_uIcc (θ i) (φ i)) left_mem_uIcc right_mem_uIcc (by linarith [s.2.2]) s.2.1 (by ring)
  have hm : ∀ i s, ((-1, x i s) : ℝ × ℝ) ∈ bandDomain (h ∘ a) c' d' := fun i s =>
    ⟨show |(-1 : ℝ)| ≤ 1 by simp, hsub (hal i _ (hx i s))⟩
  have hlev : ∀ {y y' : LevelOff h γ t},
      ((y : {y : M // h y = t}) : M) = ((y' : {y : M // h y = t}) : M) → y = y' :=
    fun hy => Subtype.ext (Subtype.ext hy)
  have hcx : ∀ i, Continuous fun s : I => (⟨_, hm i s⟩ : ↥(bandDomain (h ∘ a) c' d')) :=
    fun i => Continuous.subtype_mk (by fun_prop) _
  have hba : ∀ i (z : ↥(bandDomain (h ∘ a) c' d')), (z : ℝ × ℝ) = (-1, θ i) →
      pa.base i = hp.push z := fun i z hz => hlev (by
    show pushProj h Θ t Φ η (ψ (w i (2 * ((0 : I) : ℝ) - 1))) = pushProj h Θ t Φ η (ψ z)
    rw [Icc.coe_zero, mul_zero, zero_sub, G.family.left, hz])
  have hbb : ∀ i (z : ↥(bandDomain (h ∘ a) c' d')), (z : ℝ × ℝ) = (-1, φ i) →
      pb.base i = hp.push z := fun i z hz => hlev (by
    show pushProj h Θ t Φ η (ψ (v i (2 * ((0 : I) : ℝ) - 1))) = pushProj h Θ t Φ η (ψ z)
    rw [Icc.coe_zero, mul_zero, zero_sub, G'.family.left, hz])
  let S : ∀ i, Path (pa.base i) (pb.base i) := fun i =>
    ⟨⟨fun s => hp.push ⟨_, hm i s⟩, hp.push.continuous.comp (hcx i)⟩,
      (hba i _ (by simp [x])).symm, (hbb i _ (by simp [x])).symm⟩
  refine ⟨fun i => Path.Homotopic.Quotient.mk (S i), fun i z z' hz hz' => ?_, fun i k e₀ e₁ => ?_,
    ?_⟩
  · refine ⟨⟨⟨fun s => ⟨_, hm i s⟩, hcx i⟩, Subtype.ext (by simp [x, hz]),
      Subtype.ext (by simp [x, hz'])⟩, fun s => rfl, hba i z hz, hbb i z' hz', ?_⟩
    rw [← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  · rw [← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hp.push_congr ?_))
    have hθ : θ (i + k * n) = θ i + k := by
      have h0 := congrArg Prod.snd (G.family.period_mul i k (-1))
      rw [G.family.left, G.family.left] at h0
      simpa using h0
    have hφ : φ (i + k * n) = φ i + k := by
      have h0 := congrArg Prod.snd (G'.family.period_mul i k (-1))
      rw [G'.family.left, G'.family.left] at h0
      simpa using h0
    show coverMap (ψ (-1, x (i + k * n) s)) = coverMap (ψ (-1, x i s))
    rw [show ((-1, x (i + k * n) s) : ℝ × ℝ) = (-1, x i s) + (0, (k : ℝ)) by
      simp only [x, hθ, hφ, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]; ring]
    exact hS.coverMap_add_int _ k
  -- the square of an arc, its two segments and the arc of the other level
  have harc : ∀ l, ((pa.arc l).trans (S (l + (τ + e)))).Homotopic ((S l).trans (pb.arc l)) := by
    intro l
    let y : I → ℝ := fun s => x (l + (τ + e)) s - δ
    have hy : ∀ s, coverMap (ψ (1, y s)) = coverMap (ψ (-1, x (l + (τ + e)) s)) := fun s => by
      rw [hS.seam, coverMap_shift]
      simp [y]
    have hm' : ∀ s, ((1, y s) : ℝ × ℝ) ∈ bandDomain (h ∘ a) c' d' := fun s =>
      mem_bandDomain_of_coverMap_eq hS (hm _ s) (by simp) (hy s)
    have hh' : ∀ s, (h ∘ a) (1, y s) ∈ uIcc ta tb := fun s => by
      show h (a (1, y s)) ∈ _
      rw [← hS.lift (1, y s) (hm' s).1, hy, hS.lift _ (hm _ s).1]
      exact hal _ _ (hx _ s)
    have hθr : θ' (l + τ) = y 0 := by
      simp [y, x, ← show l + τ + e = l + (τ + e) by ring, ← he]
    have hφr : φ' (l + τ) = y 1 := by
      simp [y, x, ← show l + τ + e = l + (τ + e) by ring, ← he']
    have hmw := mem_bandDomain_arc G hta l
    have hmv := mem_bandDomain_arc G' htb l
    have hcw : Continuous fun s : I => (⟨_, hmw s⟩ : ↥(bandDomain (h ∘ a) c' d')) :=
      ((G.family.arc l).smooth.continuous.comp (by fun_prop)).subtype_mk _
    have hcv : Continuous fun s : I => (⟨_, hmv s⟩ : ↥(bandDomain (h ∘ a) c' d')) :=
      ((G'.family.arc l).smooth.continuous.comp (by fun_prop)).subtype_mk _
    let Wa : Path (⟨_, hm l 0⟩ : ↥(bandDomain (h ∘ a) c' d')) ⟨_, hm' 0⟩ :=
      ⟨⟨_, hcw⟩, Subtype.ext (by simp [x, G.family.left]),
        Subtype.ext (by norm_num [G.family.right, hθr])⟩
    let Ar : Path (⟨_, hm' 0⟩ : ↥(bandDomain (h ∘ a) c' d')) ⟨_, hm' 1⟩ :=
      ⟨⟨fun s => ⟨_, hm' s⟩, Continuous.subtype_mk (by fun_prop) _⟩, rfl, rfl⟩
    let Al : Path (⟨_, hm l 0⟩ : ↥(bandDomain (h ∘ a) c' d')) ⟨_, hm l 1⟩ :=
      ⟨⟨fun s => ⟨_, hm l s⟩, hcx l⟩, rfl, rfl⟩
    let Wb : Path (⟨_, hm l 1⟩ : ↥(bandDomain (h ∘ a) c' d')) ⟨_, hm' 1⟩ :=
      ⟨⟨_, hcv⟩, Subtype.ext (by simp [x, G'.family.left]),
        Subtype.ext (by norm_num [G'.family.right, hφr])⟩
    have hh := htr (Wa.trans Ar) (Al.trans Wb)
      (fun s => by
        rw [Path.trans_apply]
        split_ifs
        exacts [((G.family.arc l).level _ (time_mem _)).symm ▸ left_mem_uIcc, hh' _])
      fun s => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hal l _ (hx l _), ((G'.family.arc l).level _ (time_mem _)).symm ▸ right_mem_uIcc]
    have hs : pa.base l = hp.push ⟨_, hm l 0⟩ := hba l _ (by simp [x])
    have hf : pb.base (l + (τ + e)) = hp.push ⟨_, hm' 1⟩ :=
      (hbb _ ⟨_, hm (l + (τ + e)) 1⟩ (by simp [x])).trans (hp.push_congr (hy 1).symm)
    convert hh.pathCast hs hf using 1
    · refine Path.ext (funext fun s => ?_)
      simp only [Path.trans_apply, Path.map_coe, Path.cast_coe, comp_apply]
      split_ifs
      exacts [hlev rfl, hp.push_congr (hy _).symm]
    · refine Path.ext (funext fun s => ?_)
      simp only [Path.trans_apply, Path.map_coe, Path.cast_coe, comp_apply]
      split_ifs
      exacts [rfl, hlev rfl]
  have harc' : ∀ l, Path.Homotopic.Quotient.mk (pb.arc l) =
      ((Path.Homotopic.Quotient.mk (S l)).symm.trans (Path.Homotopic.Quotient.mk (pa.arc l))).trans
        (Path.Homotopic.Quotient.mk (S (l + (τ + e)))) := fun l => by
    have h1 := Path.Homotopic.Quotient.eq.2 (harc l)
    simp only [Path.Homotopic.Quotient.mk_trans] at h1
    rw [Path.Homotopic.Quotient.trans_assoc, h1, ← Path.Homotopic.Quotient.trans_assoc]
    simp
  refine ⟨harc', fun l k => ?_⟩
  have hcast : ∀ {i i' : ℤ} (hi : i' = i), Path.Homotopic.Quotient.mk (S i') =
      (Path.Homotopic.Quotient.mk (S i)).cast (by rw [hi]) (by rw [hi]) := by
    rintro i i' rfl
    simp
  induction k with
  | zero =>
    simp only [IsPushed.run, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_refl]
    rw [hcast (show l + ((0 : ℕ) : ℤ) * (τ + e) = l by simp)]
    have key : ∀ {x y x' y' : LevelOff h γ t} (p : Path.Homotopic.Quotient x y) (hx : x' = x)
        (hy : y' = y),
        (p.symm.trans ((Path.Homotopic.Quotient.refl x).cast rfl hx)).trans (p.cast hx hy) =
          (Path.Homotopic.Quotient.refl y).cast rfl hy := by
      intro x y x' y' p hx hy
      subst hx hy
      simp
    exact (key _ _ _).symm
  | succ k ih =>
    simp only [IsPushed.run, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans, ih,
      harc']
    rw [hcast (show l + ((k + 1 : ℕ) : ℤ) * (τ + e) = l + k * (τ + e) + (τ + e) by
      push_cast; ring)]
    have key : ∀ {A A' B B' C C' D D' : LevelOff h γ t} (Kl : Path.Homotopic.Quotient A A')
        (R : Path.Homotopic.Quotient A B) (Km : Path.Homotopic.Quotient B B')
        (W : Path.Homotopic.Quotient B C) (Kn : Path.Homotopic.Quotient C C')
        (hC : D = C) (hC' : D' = C'),
        ((((Kl.symm.trans R).trans Km).trans ((Km.symm.trans W).trans Kn)).cast rfl hC') =
          (Kl.symm.trans ((R.trans W).cast rfl hC)).trans (Kn.cast hC hC') := by
      intro A A' B B' C C' D D' Kl R Km W Kn hC hC'
      subst hC hC'
      simp [Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc Km]
    exact key _ _ _ _ _ _ _

/-- **A join for the opposite height is a join.** -/
theorem IsEdgeJoin.of_neg {z₀ z : ↥(bandDomain ((fun x => -h x) ∘ a) (-d') (-c'))}
    {K : Path.Homotopic.Quotient (hp.neg.push z₀) (hp.neg.push z)}
    (hK : hp.neg.IsEdgeJoin z₀ z K) :
    hp.IsEdgeJoin ⟨z₀, (bandDomain_neg (h ∘ a) c' d').subset z₀.2⟩
      ⟨z, (bandDomain_neg (h ∘ a) c' d').subset z.2⟩
      ((K.map (levelOffNeg h γ t : C(_, _))).cast (hp.push_neg _).symm (hp.push_neg _).symm) := by
  obtain ⟨z', Y, he, hz, hY, rfl⟩ := hK
  refine ⟨⟨z', (bandDomain_neg (h ∘ a) c' d').subset z'.2⟩,
    ⟨⟨fun s => ⟨Y s, (bandDomain_neg (h ∘ a) c' d').subset (Y s).2⟩,
      (continuous_subtype_val.comp Y.continuous).subtype_mk _⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩, he, hz, hY, ?_⟩
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hp.push_neg
    ⟨Y s, (bandDomain_neg (h ∘ a) c' d').subset (Y s).2⟩))

/-- **A join is one for the opposite height.** -/
theorem IsEdgeJoin.neg {z₀ z : ↥(bandDomain (h ∘ a) c' d')}
    {K : Path.Homotopic.Quotient (hp.push z₀) (hp.push z)} (hK : hp.IsEdgeJoin z₀ z K) :
    hp.neg.IsEdgeJoin ⟨z₀, (bandDomain_neg (h ∘ a) c' d').symm.subset z₀.2⟩
      ⟨z, (bandDomain_neg (h ∘ a) c' d').symm.subset z.2⟩
      ((K.map ((levelOffNeg h γ t).symm : C(_, _))).cast
        (((levelOffNeg h γ t).eq_symm_apply).2 (hp.push_neg z₀))
        (((levelOffNeg h γ t).eq_symm_apply).2 (hp.push_neg z))) := by
  obtain ⟨z', Y, he, hz, hY, rfl⟩ := hK
  refine ⟨⟨z', (bandDomain_neg (h ∘ a) c' d').symm.subset z'.2⟩,
    ⟨⟨fun s => ⟨Y s, (bandDomain_neg (h ∘ a) c' d').symm.subset (Y s).2⟩,
      (continuous_subtype_val.comp Y.continuous).subtype_mk _⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩, he, hz, hY, ?_⟩
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s =>
    (((levelOffNeg h γ t).eq_symm_apply).2 (hp.push_neg (Y s))).symm))

/-- **A class of an arc for the opposite height is one for the height.** -/
theorem IsArcClass.of_neg {w : ℝ → ℝ × ℝ}
    {z₀ z₁ : ↥(bandDomain ((fun x => -h x) ∘ a) (-d') (-c'))}
    {C : Path.Homotopic.Quotient (hp.neg.push z₀) (hp.neg.push z₁)}
    (hC : hp.neg.IsArcClass w z₀ z₁ C) :
    hp.IsArcClass w ⟨z₀, (bandDomain_neg (h ∘ a) c' d').subset z₀.2⟩
      ⟨z₁, (bandDomain_neg (h ∘ a) c' d').subset z₁.2⟩
      ((C.map (levelOffNeg h γ t : C(_, _))).cast (hp.push_neg _).symm (hp.push_neg _).symm) := by
  obtain ⟨x, x', W, K, K', hW, hK, hK', rfl⟩ := hC
  refine ⟨⟨x, (bandDomain_neg (h ∘ a) c' d').subset x.2⟩,
    ⟨x', (bandDomain_neg (h ∘ a) c' d').subset x'.2⟩,
    ⟨⟨fun s => ⟨W s, (bandDomain_neg (h ∘ a) c' d').subset (W s).2⟩,
      (continuous_subtype_val.comp W.continuous).subtype_mk _⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩, _, _, hW, IsEdgeJoin.of_neg hp hK, IsEdgeJoin.of_neg hp hK', ?_⟩
  induction K using Path.Homotopic.Quotient.ind with | mk p =>
  induction K' using Path.Homotopic.Quotient.ind with | mk p' =>
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.map_coe, Path.cast_coe, comp_apply]
  split_ifs
  exacts [rfl, hp.push_neg ⟨W _, (bandDomain_neg (h ∘ a) c' d').subset (W _).2⟩, rfl]

/-- **A class of an arc is one for the opposite height.** -/
theorem IsArcClass.neg {w : ℝ → ℝ × ℝ} {z₀ z₁ : ↥(bandDomain (h ∘ a) c' d')}
    {C : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)} (hC : hp.IsArcClass w z₀ z₁ C) :
    hp.neg.IsArcClass w ⟨z₀, (bandDomain_neg (h ∘ a) c' d').symm.subset z₀.2⟩
      ⟨z₁, (bandDomain_neg (h ∘ a) c' d').symm.subset z₁.2⟩
      ((C.map ((levelOffNeg h γ t).symm : C(_, _))).cast
        (((levelOffNeg h γ t).eq_symm_apply).2 (hp.push_neg z₀))
        (((levelOffNeg h γ t).eq_symm_apply).2 (hp.push_neg z₁))) := by
  obtain ⟨x, x', W, K, K', hW, hK, hK', rfl⟩ := hC
  refine ⟨⟨x, (bandDomain_neg (h ∘ a) c' d').symm.subset x.2⟩,
    ⟨x', (bandDomain_neg (h ∘ a) c' d').symm.subset x'.2⟩,
    ⟨⟨fun s => ⟨W s, (bandDomain_neg (h ∘ a) c' d').symm.subset (W s).2⟩,
      (continuous_subtype_val.comp W.continuous).subtype_mk _⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩, _, _, hW, IsEdgeJoin.neg hp hK, IsEdgeJoin.neg hp hK', ?_⟩
  induction K using Path.Homotopic.Quotient.ind with | mk p =>
  induction K' using Path.Homotopic.Quotient.ind with | mk p' =>
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  simp only [Path.trans_apply, Path.symm_apply, Path.map_coe, Path.cast_coe, comp_apply]
  split_ifs
  exacts [rfl, (((levelOffNeg h γ t).eq_symm_apply).2 (hp.push_neg (W _))).symm, rfl]

end IsBandPushed

end Manifold3.SeifertIsotopy

end
