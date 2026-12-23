/-
The upper end of an exceptional slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CollarPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LowerEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunGauge
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlabGraphs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.UpperEnd

/-!
# The upper end of an exceptional slab

The slab of the opposite height has the upper saddle as its lower one, so at the level
`w - r ^ 2` the data of that end are those of a lower end. Two spanning levels of the slab with
aligned crossings and discs on the same side have collars without critical levels, and loops on
either have null push, so the data move along the left edge to the corners of the lower level,
as do the classes of the arcs that persist at `w + ρ`.

## Main results

* `Manifold3.SeifertIsotopy.IsDiscGraph.homotopic_refl_level`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_upperEnd_of_neg`
* `Manifold3.SeifertIsotopy.IsBandPushed.isArcClass_arc_of_neg`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_loopDegree_run_of_neg`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.homotopic_push_between`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.eventually_exists_upperEnd`
-/

open Set Function Filter Topology Port Surface Bruschlinsky AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

section

variable {S S' N : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace N]
  {ι : Type*} {P : Finset S} {P' : Finset S'} {c : ι → C(I, S)} {c' : ι → C(I, S')}

private theorem image_graph (e : S ≃ₜ S') (hP : ∀ y, e y ∈ P' ↔ y ∈ P)
    (hc : ∀ l s, c' l s = e (c l s)) : e '' graph P c = graph P' c' := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp [Surface.graph, e.injective.mem_set_image, hP, hc, e.injective.eq_iff]

private theorem isArcGraph_image (e : S ≃ₜ S') (hP : ∀ y, e y ∈ P' ↔ y ∈ P)
    (hc : ∀ l s, c' l s = e (c l s)) (h : IsArcGraph P c) : IsArcGraph P' c' where
  ends l := by simp only [hc, hP]; exact h.ends l
  interior_notMem l s h0 h1 := by simp only [hc, hP]; exact h.interior_notMem l s h0 h1
  interior_injective l l' s s' h0 h1 he := by
    rw [hc, hc] at he
    exact h.interior_injective l l' s s' h0 h1 (e.injective he)
  fan x hx := by
    obtain ⟨y, hy, rfl⟩ := (image_graph e hP hc).superset hx
    obtain ⟨E, k, hE, h0, hk, hz⟩ := h.fan y hy
    exact ⟨e ∘ E, k, ⟨e.isOpenEmbedding.comp hE.isOpenEmbedding, hE.two_le, fun z => by
      rw [← image_graph e hP hc, comp_apply, e.injective.mem_set_image, hE.mem_iff]⟩,
      congrArg e h0, fun hm => hk (mt (hP y).2 hm), fun z hm => hz z ((hP _).1 hm)⟩

private theorem isAdjacentFace_image (e : S ≃ₜ S') {j : C(S, N)} {j' : C(S', N)}
    (hj : ∀ x, j' (e x) = j x) {Φ : C(SolidTorus, N)} {b : ℤ → C(I, Cover)} {l : ℤ} {f : Set S}
    (h : IsAdjacentFace j' Φ b l (e '' f)) : IsAdjacentFace j Φ b l f := by
  intro s
  have hr : range j' = range j := by
    rw [← funext hj]
    exact (e.surjective.range_comp j').symm
  have h' := h s
  rw [show sideTrace j' Φ = sideTrace j Φ by rw [sideTrace, sideTrace, hr], image_image] at h'
  simpa only [hj] using h'

private theorem loopDegree_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (f : C(Y, Circle)) {x : X} {y : Y} (hy : y = g x) (p : Path x x)
    (p' : Path y y) (hp : ∀ s, p' s = g (p s)) :
    loopDegree x (f.comp g) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      loopDegree y f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) := by
  subst hy
  obtain rfl : p' = p.map g.continuous := Path.ext (funext hp)
  simp only [loopDegree_apply]
  rfl

private theorem mk_map_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y))
    {x y : X} {x' y' : Y} (hx : x' = g x) (hy : y' = g y) (p : Path x y) (p' : Path x' y')
    (hp : ∀ s, p' s = g (p s)) :
    ((Path.Homotopic.Quotient.mk p).map g).cast hx hy = Path.Homotopic.Quotient.mk p' := by
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => (hp s).symm))

private theorem mk_map_cast_seam {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {x y z v : X} {x' y' z' v' : Y} (hy : y' = g y) (hv : v' = g v)
    (A : Path x y) (L : Path x z) (B : Path z v) (A' : Path x' y') (L' : Path x' z')
    (B' : Path z' v') (hA : ∀ s, A' s = g (A s)) (hL : ∀ s, L' s = g (L s))
    (hB : ∀ s, B' s = g (B s)) :
    ((((Path.Homotopic.Quotient.mk A).symm.trans (Path.Homotopic.Quotient.mk L)).trans
      (Path.Homotopic.Quotient.mk B)).map g).cast hy hv =
    ((Path.Homotopic.Quotient.mk A').symm.trans (Path.Homotopic.Quotient.mk L')).trans
      (Path.Homotopic.Quotient.mk B') := by
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_map_cast g hy hv _ _ fun s => ?_
  simp only [Path.trans_apply, Path.symm_apply, comp_apply]
  split_ifs
  exacts [hA _, hL _, hB _]

private theorem homotopic_map_conj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {x y : X} {x' y' : Y} (L : Path x y) (R : Path y y) (R₀ : Path x x)
    (L' : Path x' y') (R' : Path y' y') (R₀' : Path x' x') (hL : ∀ s, L' s = g (L s))
    (hR : ∀ s, R' s = g (R s)) (hR₀ : ∀ s, R₀' s = g (R₀ s))
    (hh : ((L.trans R).trans L.symm).Homotopic R₀) :
    ((L'.trans R').trans L'.symm).Homotopic R₀' := by
  obtain rfl : x' = g x := by simpa using hR₀ 0
  obtain rfl : y' = g y := by simpa using hR 0
  obtain rfl : L' = L.map g.continuous := Path.ext (funext hL)
  obtain rfl : R' = R.map g.continuous := Path.ext (funext hR)
  obtain rfl : R₀' = R₀.map g.continuous := Path.ext (funext hR₀)
  simpa [Path.map_trans, Path.map_symm] using hh.map g

private theorem closed_run_transfer {X : Type} [TopologicalSpace X] {A A' C C' : X}
    (Ka : Path.Homotopic.Quotient A A') (Kc : Path.Homotopic.Quotient C C')
    {R : Path.Homotopic.Quotient A C} {R' : Path.Homotopic.Quotient A' C'}
    (hR : R' = (Ka.symm.trans R).trans Kc) (el : A = C) (el' : A' = C')
    (hKc : Kc.cast el el' = Ka) :
    R.cast rfl el = (Ka.trans (R'.cast rfl el')).trans Ka.symm := by
  subst el el'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hKc ⊢
  subst hR hKc
  simp [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc Kc Kc.symm]

end

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {c d t : ℝ} {Φ : C(SolidTorus, M)}
  {b : ℤ → C(I, Cover)} {sh t' : ℤ} {η : I}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η)
  (hn : IsPushed (fun x => -h x) γ (fun s => Θ (-s)) (-d) (-c) (-t) Φ b sh t' η)
include hp hn

private theorem levelOffNeg_base (l : ℤ) : levelOffNeg h γ t (hn.base l) = hp.base l :=
  Subtype.ext (Subtype.ext (levelProj_neg h Θ t _))

private theorem levelOffNeg_arc (l : ℤ) (s : I) :
    levelOffNeg h γ t (hn.arc l s) = hp.arc l s :=
  Subtype.ext (Subtype.ext (levelProj_neg h Θ t _))

private theorem levelOffNeg_run (l : ℤ) (k : ℕ) (s : I) :
    levelOffNeg h γ t (hn.run l k s) = hp.run l k s := by
  induction k generalizing s with
  | zero => exact hp.levelOffNeg_base hn l
  | succ k ih =>
    simp only [run, Path.cast_coe, Path.trans_apply]
    split_ifs
    exacts [ih _, hp.levelOffNeg_arc hn _ _]

end IsPushed

end

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {U : Set M}
  {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t₀ : ℤ} {c c' d d' t ta tb : ℝ}
  {η : I} {n : ℕ} {τ e : ℤ} {θ θ' φ φ' : ℤ → ℝ} {w v : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}
  {Q : Finset {y : M // h y = tb}} {dd : ZMod n → C(I, {y : M // h y = tb})}
  {Qn : Finset {y : M // -h y = -tb}} {dn : ZMod n → C(I, {y : M // -h y = -tb})}

namespace IsBandPushed

/-- **The end of the opposite height in the corners of another level.** The data of an end at
`-tb` for the opposite height, carried to the corners of the level `ta` with aligned crossings. -/
theorem exists_upperEnd_of_neg (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (he : ∀ i, θ' i + δ = θ (i + e)) (G' : IsBandGraph γ a h tb τ φ φ' v Q dd)
    (he' : ∀ i, φ' i + δ = φ (i + e))
    (Gn : IsBandGraph γ a (fun x => -h x) (-tb) τ φ φ' v Qn dn)
    (hta : ta ∈ Icc c' d') (htb : tb ∈ Icc c' d') (htn : -tb ∈ Icc (-d') (-c'))
    (hal : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb)
    (htr : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous))
    {l : ℤ} (L : Path ((hp.neg.isPushed hS Gn he' htn).base l)
      ((hp.neg.isPushed hS Gn he' htn).base (l + 1)))
    (Z : C(I, Cover))
    (hZ : (∀ s, Z s ∈ pushDomain (fun x => -h x) Φ (-d) (-c) η) ∧
      Z 0 = IsStripSide.liftArc ψ Gn.family.arc l 0 ∧
      Z 1 = IsStripSide.liftArc ψ Gn.family.arc (l + 1) 0 ∧
      ∀ s, ((L s : {y : M // -h y = -t}) : M) =
        pushProj (fun x => -h x) (fun s => Θ (-s)) (-t) Φ η (Z s))
    {cap cap' : ℝ → ℝ × ℝ}
    (hcap : hp.neg.IsArcClass cap (Gn.bandCorner htn l) (Gn.bandCorner htn (l + 1))
      (Path.Homotopic.Quotient.mk L))
    (hcap' : hp.neg.IsArcClass cap' (Gn.bandCorner htn (l + (τ + e)))
      (Gn.bandCorner htn (l + 1 + (τ + e)))
      (((Path.Homotopic.Quotient.mk ((hp.neg.isPushed hS Gn he' htn).arc l)).symm.trans
        (Path.Homotopic.Quotient.mk L)).trans
          (Path.Homotopic.Quotient.mk ((hp.neg.isPushed hS Gn he' htn).arc (l + 1)))))
    (hconj : ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e) = n * jc → q * jc + t₀ * k' ≠ 0 →
      ∀ (el : (hp.neg.isPushed hS Gn he' htn).base l =
          (hp.neg.isPushed hS Gn he' htn).base (l + k' * (τ + e)))
        (el' : (hp.neg.isPushed hS Gn he' htn).base (l + 1) =
          (hp.neg.isPushed hS Gn he' htn).base (l + 1 + k' * (τ + e))),
        ((L.trans (((hp.neg.isPushed hS Gn he' htn).run (l + 1) k').cast rfl el')).trans
          L.symm).Homotopic (((hp.neg.isPushed hS Gn he' htn).run l k').cast rfl el)) :
    ∃ (H : Path ((hp.isPushed hS G he hta).base l) ((hp.isPushed hS G he hta).base (l + 1)))
      (Z' : C(I, Cover)),
      ((∀ s, Z' s ∈ pushDomain h Φ c d η) ∧ Z' 0 = IsStripSide.liftArc ψ G.family.arc l 0 ∧
        Z' 1 = IsStripSide.liftArc ψ G.family.arc (l + 1) 0 ∧
        ∀ s, ((H s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Z' s)) ∧
      hp.IsArcClass cap (G.bandCorner hta l) (G.bandCorner hta (l + 1))
        (Path.Homotopic.Quotient.mk H) ∧
      hp.IsArcClass cap' (G.bandCorner hta (l + (τ + e))) (G.bandCorner hta (l + 1 + (τ + e)))
        (((Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc l)).symm.trans
          (Path.Homotopic.Quotient.mk H)).trans
            (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc (l + 1)))) ∧
      ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e) = n * jc → q * jc + t₀ * k' ≠ 0 →
        ∀ (el : (hp.isPushed hS G he hta).base l =
            (hp.isPushed hS G he hta).base (l + k' * (τ + e)))
          (el' : (hp.isPushed hS G he hta).base (l + 1) =
            (hp.isPushed hS G he hta).base (l + 1 + k' * (τ + e))),
          ((H.trans (((hp.isPushed hS G he hta).run (l + 1) k').cast rfl el')).trans
            H.symm).Homotopic (((hp.isPushed hS G he hta).run l k').cast rfl el) := by
  let pn := hp.neg.isPushed hS Gn he' htn
  let pb := hp.isPushed hS G' he' htb
  let E := levelOffNeg h γ t
  let g : C(LevelOff (fun x => -h x) γ (-t), LevelOff h γ t) := ⟨E, E.continuous⟩
  have hb := pb.levelOffNeg_base pn
  let Lb : Path (pb.base l) (pb.base (l + 1)) :=
    (L.map E.continuous).cast (hb l).symm (hb (l + 1)).symm
  have hZd : ∀ s, Z s ∈ pushDomain h Φ c d η := fun s η' hη' =>
    ⟨neg_le_neg_iff.1 (hZ.1 s η' hη').2, neg_le_neg_iff.1 (hZ.1 s η' hη').1⟩
  refine hp.exists_upperEnd hS G he G' he' hta htb hal htr Lb Z
    ⟨hZd, hZ.2.1, hZ.2.2.1, fun s => (hZ.2.2.2 s).trans (levelProj_neg h Θ t _)⟩ ?_ ?_ ?_
  · have hg : ∀ s, Lb s = g (L s) := fun _ => rfl
    have hm := mk_map_cast g (hb l).symm (hb (l + 1)).symm L Lb hg
    have h2 := IsArcClass.of_neg hp hcap
    exact Eq.subst (motive := fun C => hp.IsArcClass cap (G'.bandCorner htb l)
      (G'.bandCorner htb (l + 1)) C) hm h2
  · have hg : ∀ s, Lb s = g (L s) := fun _ => rfl
    have hga : ∀ i s, pb.arc i s = g (pn.arc i s) := fun i s => (pb.levelOffNeg_arc pn i s).symm
    have hm := mk_map_cast_seam g (hb (l + (τ + e))).symm (hb (l + 1 + (τ + e))).symm (pn.arc l) L
      (pn.arc (l + 1)) (pb.arc l) Lb (pb.arc (l + 1)) (hga l) hg (hga (l + 1))
    have h2 := IsArcClass.of_neg hp hcap'
    exact Eq.subst (motive := fun C => hp.IsArcClass cap' (G'.bandCorner htb (l + (τ + e)))
      (G'.bandCorner htb (l + 1 + (τ + e))) C) hm h2
  · intro k' jc hk hw el el'
    have hEinj : ∀ {i j : ℤ}, pb.base i = pb.base j → pn.base i = pn.base j := fun {i j} hij =>
      E.injective (((hb i).trans hij).trans (hb j).symm)
    have hg : ∀ s, Lb s = g (L s) := fun _ => rfl
    have hgr : ∀ i s, pb.run i k' s = g (pn.run i k' s) := fun i s =>
      (pb.levelOffNeg_run pn i k' s).symm
    exact homotopic_map_conj g L ((pn.run (l + 1) k').cast rfl (hEinj el'))
      ((pn.run l k').cast rfl (hEinj el)) Lb ((pb.run (l + 1) k').cast rfl el')
      ((pb.run l k').cast rfl el) hg (hgr (l + 1)) (hgr l)
      (hconj k' jc hk hw (hEinj el) (hEinj el'))

/-- An arc with the class of the arc `l` of the level `-tb` for the opposite height has that of the
arc `l` of the level `ta`. -/
theorem isArcClass_arc_of_neg (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (he : ∀ i, θ' i + δ = θ (i + e)) (G' : IsBandGraph γ a h tb τ φ φ' v Q dd)
    (he' : ∀ i, φ' i + δ = φ (i + e))
    (Gn : IsBandGraph γ a (fun x => -h x) (-tb) τ φ φ' v Qn dn)
    (hta : ta ∈ Icc c' d') (htb : tb ∈ Icc c' d') (htn : -tb ∈ Icc (-d') (-c'))
    (hal : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb)
    (htr : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous))
    {L : ℝ → ℝ × ℝ} {l : ℤ}
    (hL : hp.neg.IsArcClass L (Gn.bandCorner htn l) (Gn.bandCorner htn (l + (τ + e)))
      (Path.Homotopic.Quotient.mk ((hp.neg.isPushed hS Gn he' htn).arc l))) :
    hp.IsArcClass L (G.bandCorner hta l) (G.bandCorner hta (l + (τ + e)))
      (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc l)) := by
  let pn := hp.neg.isPushed hS Gn he' htn
  let pb := hp.isPushed hS G' he' htb
  let g : C(LevelOff (fun x => -h x) γ (-t), LevelOff h γ t) :=
    ⟨levelOffNeg h γ t, (levelOffNeg h γ t).continuous⟩
  have hb := pb.levelOffNeg_base pn
  have hm := mk_map_cast g (hb l).symm (hb (l + (τ + e))).symm (pn.arc l) (pb.arc l)
    fun s => (pb.levelOffNeg_arc pn l s).symm
  have h2 := IsArcClass.of_neg hp hL
  exact hp.isArcClass_arc_transfer hS G he G' he' hta htb hal htr
    (Eq.subst (motive := fun C => hp.IsArcClass L (G'.bandCorner htb l)
      (G'.bandCorner htb (l + (τ + e))) C) hm h2)

/-- **Degrees of runs carried to another level.** A closed run of the level `ta` has the degree of
the run of the level `-tb` of the opposite height. -/
theorem exists_loopDegree_run_of_neg (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (he : ∀ i, θ' i + δ = θ (i + e)) (G' : IsBandGraph γ a h tb τ φ φ' v Q dd)
    (he' : ∀ i, φ' i + δ = φ (i + e))
    (Gn : IsBandGraph γ a (fun x => -h x) (-tb) τ φ φ' v Qn dn)
    (hta : ta ∈ Icc c' d') (htb : tb ∈ Icc c' d') (htn : -tb ∈ Icc (-d') (-c'))
    (hal : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb)
    (htr : ∀ {x y : ↥(bandDomain (h ∘ a) c' d')} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous))
    (f : C(LevelOff (fun x => -h x) γ (-t), Circle)) {k : ℕ} {jc : ℤ}
    (hk : (k : ℤ) * (τ + e) = n * jc) {l : ℤ}
    (el : (hp.isPushed hS G he hta).base l = (hp.isPushed hS G he hta).base (l + k * (τ + e))) :
    ∃ eln, loopDegree ((hp.isPushed hS G he hta).base l)
        (f.comp ((levelOffNeg h γ t).symm : C(_, _))) (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (((hp.isPushed hS G he hta).run l k).cast rfl el))) =
      loopDegree ((hp.neg.isPushed hS Gn he' htn).base l) f (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((hp.neg.isPushed hS Gn he' htn).run l k).cast rfl eln))) := by
  obtain ⟨K, -, hK, -, hrun⟩ := hp.exists_levelTransfer hS G he G' he' hta htb hal htr
  let pn := hp.neg.isPushed hS Gn he' htn
  let pb := hp.isPushed hS G' he' htb
  let E := levelOffNeg h γ t
  have hb := pb.levelOffNeg_base pn
  have hi : l + k * (τ + e) = l + jc * n := by rw [hk]; ring
  have elb : pb.base l = pb.base (l + k * (τ + e)) := by
    rw [hi]
    refine hp.push_congr (z := G'.bandCorner htb l) (z' := G'.bandCorner htb (l + jc * n)) ?_
    show coverMap (ψ (v l _)) = coverMap (ψ (v (l + jc * n) _))
    rw [G'.family.period_mul, hS.coverMap_add_int]
  refine ⟨E.injective (((hb l).trans elb).trans (hb _).symm), ?_⟩
  have hKper : ∀ i, i = l + jc * n → ∀ e₀ e₁, (K i).cast e₀ e₁ = K l := by
    rintro i rfl
    exact hK l jc
  have hclosed : Path.Homotopic.Quotient.mk (((hp.isPushed hS G he hta).run l k).cast rfl el) =
      ((K l).trans ((Path.Homotopic.Quotient.mk (pb.run l k)).cast rfl elb)).trans (K l).symm :=
    (Path.Homotopic.Quotient.mk_cast _ _ _).trans
      (closed_run_transfer (K l) _ (hrun l k) el elb (hKper _ hi el elb))
  obtain ⟨S, hS₀⟩ := Path.Homotopic.Quotient.mk_surjective (K l)
  let g : C(LevelOff h γ t, LevelOff (fun x => -h x) γ (-t)) := ⟨E.symm, E.symm.continuous⟩
  have hgr : ∀ s, ((pn.run l k).cast rfl (E.injective (((hb l).trans elb).trans (hb _).symm))) s =
      g (((pb.run l k).cast rfl elb) s) := fun s =>
    E.eq_symm_apply.2 (pb.levelOffNeg_run pn l k s)
  have hconj : loopDegree ((hp.isPushed hS G he hta).base l) (f.comp g) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((hp.isPushed hS G he hta).run l k).cast rfl el))) =
      loopDegree (pb.base l) (f.comp g) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((pb.run l k).cast rfl elb))) := by
    rw [hclosed, ← hS₀, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, loopDegree_conj_path]
  exact hconj.trans (loopDegree_map g f (E.eq_symm_apply.2 (hb l)) ((pb.run l k).cast rfl elb)
    ((pn.run l k).cast rfl (E.injective (((hb l).trans elb).trans (hb _).symm))) hgr)

end IsBandPushed

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M} {U : Set ℝ} {t₀ v w t₁ : ℝ} {V V' : Set M} {Φ Φ' : C(SolidTorus, M)}
  {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' : ℕ} {κ κ' : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Loops on the level of a graph with discs have null push** into the side without discs. -/
theorem IsDiscGraph.homotopic_refl_level {m : ℕ} {τ e e' : ℤ} {t : ℝ} {θ θ' : ℤ → ℝ}
    {u : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = t}}
    {cc : ZMod (α * (2 * m)) → C(I, {y : M // h y = t})}
    (D : IsDiscGraph γ α a h t Φ Φ' ψ ψ' δ δ' q κ τ e e' θ θ' u P cc) (B : IsBandMap γ α a)
    (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : q ≠ 0)
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0)
    [ConnectedSpace {y : M // h y = t}] {N : ℕ} (hN : IsHomologyFinite {y : M // h y = t} N)
    {Θ : ℝ → M → M} {c d T c' d' : ℝ} {η : I}
    (hp : IsBandPushed h γ Θ a c d T Φ' ψ' c' d' η) (ht : t ∈ Icc c' d')
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ T) x))
    {x : ↥(bandDomain (h ∘ a) c' d')} (Z : Path x x) (hZ : ∀ s, h (a (Z s)) = t) :
    (Z.map hp.push.continuous).Homotopic (Path.refl _) := by
  have hn : α * (2 * m) ≠ 0 := (Nat.mul_pos (by have := B.two_le; omega)
    (by have := D.pos; omega)).ne'
  have : NeZero (α * (2 * m)) := ⟨hn⟩
  have : CompactSpace {y : M // h y = t} := isCompact_iff_compactSpace.1
    (isClosed_eq hp.continuous continuous_const : IsClosed {y | h y = t}).isCompact
  obtain ⟨_⟩ := D.surface
  have hcd : t ∈ Icc c d := by
    have hm := hp.height _ (IsBandPushed.mem_bandDomain_arc D.band ht 0 0) 0 η.2.1
    rwa [show pushPoint Φ' 0 (ψ' (u 0 (2 * ((0 : I) : ℝ) - 1))) =
      a (u 0 (2 * ((0 : I) : ℝ) - 1)) by
        rw [pushPoint, ContinuousMap.comp_apply, ContinuousMap.comp_apply, shrinkCover_zero]
        exact hS'.lift _ (D.band.mem_strip 0 0), ← D.band.arcs, (cc (0 : ℤ) 0).2] at hm
  have hmeet : ∀ y : {y : M // h y = t}, (connectedComponent y ∩ graph P cc).Nonempty :=
    fun y => ⟨cc 0 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      Or.inr (mem_iUnion.2 ⟨0, mem_range_self 0⟩)⟩
  have hcov : ∀ y ∈ graph P cc, ∀ᶠ z : {y : M // h y = t} in 𝓝 y,
      (z : M) ∈ V' ∪ V ∨ z ∈ graph P cc := fun y hy => by
    filter_upwards [D.band.eventually_mem_graph B hy] with z hz
    by_cases hband : (z : M) ∈ a '' strip
    · exact Or.inr (hz hband)
    · exact Or.inl ((union_comm V' V).trans hcompl |>.superset hband)
  exact hp.homotopic_refl_on_spanning_level hS' D.band D.seam' B hS hVV.symm
    ((union_comm _ _).trans hcompl) D.arcGraph hcd ht (Int.natCast_ne_zero.2 hq) hfree hN hmeet
    (fun y hy => exists_face_cases
      (hS'.isGraphSide hS D.band B hp.continuous hVV.symm ((union_comm _ _).trans hcompl) D.seam')
      (hS.isGraphSide hS' D.band B hp.continuous hVV hcompl D.seam) D.arcGraph
      IsEmbedding.subtypeVal (fun v hv => (D.band.exists_start B hv).elim fun l hl => ⟨_, hl⟩)
      hVV.symm hcov hmeet D.annuli D.discs hy)
    (k := α * (2 * m)) (jc := τ + (2 * m : ℕ) * e') (by ring)
    (D.winding_ne heuler (Int.natCast_ne_zero.2 hn) (by ring)) Z hZ

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Between two levels of the slab with discs on one side** paths with the same ends have
homotopic pushes into the other side. -/
theorem Thin.IsEventSlab.homotopic_push_between (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (B : IsBandMap γ α a) (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : q ≠ 0)
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0) {ta tb : ℝ} (hva : v < ta)
    (hab : ta ≤ tb) (hbw : tb < w) [ConnectedSpace {y : M // h y = ta}]
    [ConnectedSpace {y : M // h y = tb}] {N N' : ℕ} (hN : IsHomologyFinite {y : M // h y = ta} N)
    (hN' : IsHomologyFinite {y : M // h y = tb} N') {m : ℕ} {τ e e' : ℤ} {θ θ' φ φ' : ℤ → ℝ}
    {u u' : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
    {cc : ZMod (α * (2 * m)) → C(I, {y : M // h y = ta})} {P' : Finset {y : M // h y = tb}}
    {cc' : ZMod (α * (2 * m)) → C(I, {y : M // h y = tb})}
    (D : IsDiscGraph γ α a h ta Φ Φ' ψ ψ' δ δ' q κ τ e e' θ θ' u P cc)
    (D' : IsDiscGraph γ α a h tb Φ Φ' ψ ψ' δ δ' q κ τ e e' φ φ' u' P' cc')
    {Θ : ℝ → M → M} {c d T ρ : ℝ} {η : I} (hρ₀ : 0 < ρ)
    (hp : IsBandPushed h γ Θ a c d T Φ' ψ' (v - ρ) (w + ρ) η)
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ T) x))
    {x y : ↥(bandDomain (h ∘ a) (v - ρ) (w + ρ))} (p p' : Path x y)
    (hps : ∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) (hps' : ∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) :
    (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous) := by
  have hlev : uIcc ta tb = Icc ta tb := uIcc_of_le hab
  obtain ⟨ε, hε, hεv, hεw, hregε⟩ : ∃ ε > 0, v - ρ ≤ ta - ε ∧ tb + ε ≤ w + ρ ∧
      ∀ x, x ∈ Icc (ta - ε) ta ∨ x ∈ Icc tb (tb + ε) → IsRegularLevel (h ∘ a) x := by
    have key : ∀ x ∈ Ioo v w, IsRegularLevel (h ∘ a) x →
        ∀ᶠ y in 𝓝 x, IsRegularLevel (h ∘ a) y := fun x hx hreg => by
      have hx' : x ∈ Ioo t₀ t₁ := ⟨hs.lower.trans hx.1, hx.2.trans hs.upper⟩
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2, hs.finite.isClosed.isOpen_compl.mem_nhds
        (show x ∈ {y ∈ Icc t₀ t₁ | ¬IsRegularLevel (h ∘ a) y}ᶜ from fun hn => hn.2 hreg)]
        with y hy hy'
      exact not_not.1 fun hn => hy' ⟨Ioo_subset_Icc_self hy, hn⟩
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1
      (key ta ⟨hva, hab.trans_lt hbw⟩ D.band.regular)
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1
      (key tb ⟨hva.trans_le hab, hbw⟩ D'.band.regular)
    refine ⟨min (min ε₁ ε₂) ρ / 2, by positivity, ?_, ?_, fun x hx => ?_⟩
    · linarith [min_le_right (min ε₁ ε₂) ρ, hρ₀]
    · linarith [min_le_right (min ε₁ ε₂) ρ, hρ₀]
    have h1 := (min_le_left (min ε₁ ε₂) ρ).trans (min_le_left ε₁ ε₂)
    have h2 := (min_le_left (min ε₁ ε₂) ρ).trans (min_le_right ε₁ ε₂)
    have h3 : 0 < min (min ε₁ ε₂) ρ := lt_min (lt_min hε₁ hε₂) hρ₀
    rcases hx with hx | hx
    · exact hb₁ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · exact hb₂ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hpm := hp.mono hεv hεw
  rw [hlev] at hps hps'
  have hsub : ∀ {z : ℝ}, z ∈ Icc ta tb → z ∈ Icc (ta - ε) (tb + ε) := fun hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let x₁ : ↥(bandDomain (h ∘ a) (ta - ε) (tb + ε)) := ⟨x, x.2.1, hsub (p.source ▸ hps 0)⟩
  let y₁ : ↥(bandDomain (h ∘ a) (ta - ε) (tb + ε)) := ⟨y, y.2.1, hsub (p.target ▸ hps 1)⟩
  let p₁ : Path x₁ y₁ := ⟨⟨fun s => ⟨p s, (p s).2.1, hsub (hps s)⟩,
    (continuous_subtype_val.comp p.continuous).subtype_mk _⟩, Subtype.ext (by simp [x₁]),
    Subtype.ext (by simp [y₁])⟩
  let p₂ : Path x₁ y₁ := ⟨⟨fun s => ⟨p' s, (p' s).2.1, hsub (hps' s)⟩,
    (continuous_subtype_val.comp p'.continuous).subtype_mk _⟩, Subtype.ext (by simp [x₁]),
    Subtype.ext (by simp [y₁])⟩
  exact hpm.homotopic_push_of_collars (c₂ := ta) (d₂ := tb) (by linarith) hab (by linarith)
    (fun z hz => hregε z (Or.inl hz)) (fun z hz => hregε z (Or.inr hz))
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    (fun z hz x Z hZ => by
      rcases hz with rfl | rfl
      · exact D.homotopic_refl_level B hS hS' hVV hcompl hq heuler hN hpm
          ⟨by linarith, by linarith⟩ hfree Z hZ
      · exact D'.homotopic_refl_level B hS hS' hVV hcompl hq heuler hN' hpm
          ⟨by linarith, by linarith⟩ hfree Z hZ) p₁ p₂ hps hps'

/-- **The upper end of a slab**, in the corners of a spanning level below it. The discs are on the
side `V`, the band is pushed into `V'`. -/
theorem Thin.IsEventSlab.eventually_exists_upperEnd (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a) (Gp : IsGeneralPosition h γ a)
    (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : q ≠ 0)
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < ρ ∧ ∀ {ta tb : ℝ}, v < ta → ta ≤ tb →
      tb = w - r ^ 2 → ∀ [ConnectedSpace {y : M // h y = ta}]
        [ConnectedSpace {y : M // h y = tb}] {N N' : ℕ},
      IsHomologyFinite {y : M // h y = ta} N → IsHomologyFinite {y : M // h y = tb} N' →
      ∀ {m : ℕ} {τ e e' : ℤ} {θ θ' φ φ' : ℤ → ℝ} {u u' : ℤ → ℝ → ℝ × ℝ}
        {P : Finset {y : M // h y = ta}} {cc : ZMod (α * (2 * m)) → C(I, {y : M // h y = ta})}
        {P' : Finset {y : M // h y = tb}} {cc' : ZMod (α * (2 * m)) → C(I, {y : M // h y = tb})}
        (D : IsDiscGraph γ α a h ta Φ Φ' ψ ψ' δ δ' q κ τ e e' θ θ' u P cc),
      IsDiscGraph γ α a h tb Φ Φ' ψ ψ' δ δ' q κ τ e e' φ φ' u' P' cc' →
      (∀ i, {-1} ×ˢ uIcc (θ i) (φ i) ⊆ bandDomain (h ∘ a) ta tb ∧
        {1} ×ˢ uIcc (θ' i) (φ' i) ⊆ bandDomain (h ∘ a) ta tb) →
      ∀ {Θ : ℝ → M → M} {c d T : ℝ} {η : I}
        (hp : IsBandPushed h γ Θ a c d T Φ' ψ' (v - ρ) (w + ρ) η)
        (hp' : IsPushed h γ Θ c d T Φ' (IsStripSide.liftArc ψ' D.band.family.arc)
          (τ + (2 * m : ℕ) * e') κ' η)
        (hta : ta ∈ Icc (v - ρ) (w + ρ)),
        (∀ x, h (Φ' (coverMap x)) ∈ Icc (v - ρ) (w + ρ) → x ∈ pushDomain h Φ' c d η) →
        (∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ T) x)) →
      ∃ (k : ℤ) (θ₁ θ₁' : ℤ → ℝ) (H : Path (hp'.base k) (hp'.base (k + 1))) (Z : C(I, Cover))
        (f : C(LevelOff h γ T, Circle)),
        (IsCrossings (fun s => h (a (-1, s))) (w + ρ) θ₁ ∧
          IsCrossings (fun s => h (a (1, s))) (w + ρ) θ₁' ∧
          (∀ l, θ₁ (l + (α * (2 * m) : ℕ)) = θ₁ l + 1) ∧
          (∀ l, θ₁' (l + (α * (2 * m) : ℕ)) = θ₁' l + 1) ∧
          ∀ l, ({-1} ×ˢ uIcc (θ₁ l) (θ l) : Set (ℝ × ℝ)) ⊆ bandDomain (h ∘ a) ta (w + ρ) ∧
            ({1} ×ˢ uIcc (θ₁' l) (θ' l) : Set (ℝ × ℝ)) ⊆ bandDomain (h ∘ a) ta (w + ρ)) ∧
        ((∀ s, Z s ∈ pushDomain h Φ' c d η) ∧
          Z 0 = IsStripSide.liftArc ψ' D.band.family.arc k 0 ∧
          Z 1 = IsStripSide.liftArc ψ' D.band.family.arc (k + 1) 0 ∧
          ∀ s, ((H s : {y : M // h y = T}) : M) = pushProj h Θ T Φ' η (Z s)) ∧
        (∃ cap, IsSideArc (fun z => -(h ∘ a) z) (-(w + ρ)) (-1) (θ₁ k) (θ₁ (k + 1)) cap ∧
          θ₁ (k + 1) < θ₁ k + (α : ℝ)⁻¹ ∧
          hp.IsArcClass cap (D.band.bandCorner hta k) (D.band.bandCorner hta (k + 1))
            (Path.Homotopic.Quotient.mk H)) ∧
        (∃ cap, IsSideArc (fun z => -(h ∘ a) z) (-(w + ρ)) 1 (θ₁' (k + τ)) (θ₁' (k + 1 + τ)) cap ∧
          θ₁' (k + 1 + τ) < θ₁' (k + τ) + (α : ℝ)⁻¹ ∧
          hp.IsArcClass cap (D.band.bandCorner hta (k + (τ + (2 * m : ℕ) * e')))
            (D.band.bandCorner hta (k + 1 + (τ + (2 * m : ℕ) * e')))
            (((Path.Homotopic.Quotient.mk (hp'.arc k)).symm.trans
              (Path.Homotopic.Quotient.mk H)).trans
                (Path.Homotopic.Quotient.mk (hp'.arc (k + 1))))) ∧
        (∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
          (q' : ℤ) * jc + κ' * k' ≠ 0 →
          ∀ (el : hp'.base k = hp'.base (k + k' * (τ + (2 * m : ℕ) * e')))
            (el' : hp'.base (k + 1) = hp'.base (k + 1 + k' * (τ + (2 * m : ℕ) * e'))),
            ((H.trans ((hp'.run (k + 1) k').cast rfl el')).trans H.symm).Homotopic
              ((hp'.run k k').cast rfl el)) ∧
        (∀ k' : ℕ, 0 < k' →
          (∀ i : ℕ, i < k' → ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e') → i = 0) →
          ∀ jc : ℤ, (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
          ∀ l ∈ ({k, k + 1} : Set ℤ),
          ∀ el : hp'.base l = hp'.base (l + k' * (τ + (2 * m : ℕ) * e')),
          IsUnit (Multiplicative.toAdd (loopDegree (hp'.base l) f (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((hp'.run l k').cast rfl el)))))) ∧
        (∀ l : ℤ, (∀ i : ℕ, ¬((α * (2 * m) : ℕ) : ℤ) ∣ l + i * (τ + (2 * m : ℕ) * e') - k ∧
            ¬((α * (2 * m) : ℕ) : ℤ) ∣ l + i * (τ + (2 * m : ℕ) * e') - (k + 1)) →
          ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + (2 * m : ℕ) * e') = (α * (2 * m) : ℕ) * jc →
          ∀ el : hp'.base l = hp'.base (l + k' * (τ + (2 * m : ℕ) * e')),
          loopDegree (hp'.base l) f (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((hp'.run l k').cast rfl el))) = 1) ∧
        (∀ i, θ₁' i + δ' = θ₁ (i + (2 * m : ℕ) * e')) ∧
        ∀ l : ℤ, ¬((α * (2 * m) : ℕ) : ℤ) ∣ l - k → ¬((α * (2 * m) : ℕ) : ℤ) ∣ l - (k + 1) →
          ∃ wA, IsBandArc (h ∘ a) (w + ρ) wA ∧ wA (-1) = (-1, θ₁ l) ∧ wA 1 = (1, θ₁' (l + τ)) ∧
            hp.IsArcClass wA (D.band.bandCorner hta l)
              (D.band.bandCorner hta (l + (τ + (2 * m : ℕ) * e')))
              (Path.Homotopic.Quotient.mk (hp'.arc l)) := by
  have hlow := hs.neg.eventually_exists_lowerEnd hh.neg B Gp.neg hS hS' hVV hcompl
    (Int.natCast_ne_zero.2 hq)
  filter_upwards [hlow, self_mem_nhdsWithin] with ρ hρ hρ₀
  rw [show -w - ρ = -(w + ρ) by ring, show -v + ρ = -(v - ρ) by ring] at hρ
  filter_upwards [hρ, self_mem_nhdsWithin] with r ⟨hr, hend⟩ hr₀
  refine ⟨hr, ?_⟩
  intro ta tb hva hab htb_eq _ _ N N' hN hN' m τ e e' θ θ' φ φ' u u' P cc P' cc' D D' hal Θ c d T η
    hp hp' hta hdom hfree
  replace hρ₀ : 0 < ρ := hρ₀
  replace hr₀ : 0 < r := hr₀
  have hbw : tb < w := by nlinarith
  have htb : tb ∈ Icc (v - ρ) (w + ρ) := ⟨by linarith, by linarith⟩
  -- the level above as a level of the opposite height
  obtain ⟨Pn, cn, Gn, -, hcn⟩ := D'.band.exists_neg
  let φe : {y : M // h y = tb} ≃ₜ {y : M // -h y = -tb} :=
    (Homeomorph.refl M).subtype fun _ => neg_inj.symm
  have hP : ∀ y, φe y ∈ Pn ↔ y ∈ P' := fun y =>
    (Gn.vertices _).trans (D'.band.vertices y).symm
  have hc : ∀ l s, cn l s = φe (cc' l s) := fun l s => Subtype.ext (hcn l s)
  have : ConnectedSpace {y : M // -h y = -tb} := φe.surjective.connectedSpace φe.continuous
  have hface : ∀ y, connectedComponentIn (graph Pn cn)ᶜ (φe y) =
      φe '' connectedComponentIn (graph P' cc')ᶜ y := fun y => by
    rw [← image_graph φe hP hc, ← φe.image_compl]
    by_cases hy : y ∈ (graph P' cc')ᶜ
    · exact (φe.image_connectedComponentIn hy).symm
    · rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty
        (by rwa [φe.injective.mem_set_image]), image_empty]
  have hχe : ∀ f : Set {y : M // h y = tb},
      eulerCharacteristic ↥(φe '' f) = eulerCharacteristic ↥f := fun f =>
    (eulerCharacteristic_eq_of_homotopyEquiv (φe.image f).toHomotopyEquiv).symm
  have hdn : IsMeridianDiscSide ⟨Subtype.val, continuous_subtype_val⟩ (graph Pn cn) Φ
      (IsStripSide.liftArc ψ Gn.family.arc) (τ + (2 * m : ℕ) * e) (α * (2 * m)) := by
    intro l l' y y' hl hl'
    obtain ⟨y, rfl⟩ := φe.surjective y
    obtain ⟨y', rfl⟩ := φe.surjective y'
    rw [hface] at hl hl' ⊢
    rw [hface, hχe, φe.injective.image_injective.eq_iff]
    exact D'.discs l l' y y' (isAdjacentFace_image φe (fun _ => rfl) hl)
      (isAdjacentFace_image φe (fun _ => rfl) hl')
  have hχn : ∀ (l : ℤ) (y : {y : M // -h y = -tb}), IsAdjacentFace
      ⟨Subtype.val, continuous_subtype_val⟩ Φ' (IsStripSide.liftArc ψ' Gn.family.arc) l
      (connectedComponentIn (graph Pn cn)ᶜ y) →
      eulerCharacteristic ↥(connectedComponentIn (graph Pn cn)ᶜ y) = 0 := fun l y hl => by
    obtain ⟨y, rfl⟩ := φe.surjective y
    rw [hface] at hl ⊢
    rw [hχe]
    exact D'.annuli l y (isAdjacentFace_image φe (fun _ => rfl) hl)
  have hm := D.pos
  have hα := B.two_le
  have hsh : ∀ i : ℤ, Even (τ + (2 * m : ℕ) * i) := fun i =>
    D.even.add (by push_cast; exact ⟨m * i, by ring⟩)
  have htn : -tb ∈ Icc (-(w + ρ)) (-(v - ρ)) := ⟨neg_le_neg htb.2, neg_le_neg htb.1⟩
  set pn := hp.neg.isPushed hS' Gn D'.seam' htn
  obtain ⟨k, θ₁, θ₁', L, Z, f, ⟨hC, hC', hper, hper', hedge⟩, ⟨hZd, hZ0, hZ1, hZs⟩,
      ⟨cap, hcap, hlen, hclass⟩, ⟨cap', hcap', hlen', hclass'⟩, hconj, hunit, hone, hseam, hpers⟩ :=
    hend (show -tb = -w + r ^ 2 by rw [htb_eq]; ring)
      (hN'.of_homotopyEquiv φe.symm.toHomotopyEquiv) Gn D'.mono D'.mono'
      (isArcGraph_image φe hP hc D'.arcGraph) (by nlinarith) ((even_two_mul m).mul_left α)
      D'.seam D'.seam' (hsh e) (hsh e') hdn hχn hp.neg pn htn
      (fun x hx η' hη' => by
        have h' := hdom x ⟨neg_le_neg_iff.1 hx.2, neg_le_neg_iff.1 hx.1⟩ η' hη'
        exact ⟨neg_le_neg h'.2, neg_le_neg h'.1⟩)
      (fun x => by
        have := hfree (levelOffNeg h γ T x)
        exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective _
          (FundamentalGroup.map_homeomorph_bijective (levelOffNeg h γ T) x)).symm)
  have htr : ∀ {x y : ↥(bandDomain (h ∘ a) (v - ρ) (w + ρ))} (p p' : Path x y),
      (∀ s, (h ∘ a) (p s) ∈ uIcc ta tb) → (∀ s, (h ∘ a) (p' s) ∈ uIcc ta tb) →
        (p.map hp.push.continuous).Homotopic (p'.map hp.push.continuous) :=
    hs.homotopic_push_between B hS hS' hVV hcompl hq heuler hva hab hbw hN hN' D D'
    hρ₀ hp hfree
  have hal' : ∀ i, ∀ x ∈ uIcc (θ i) (φ i), h (a (-1, x)) ∈ uIcc ta tb := fun i x hx =>
    uIcc_of_le hab ▸ ((hal i).1 (mk_mem_prod (mem_singleton _) hx)).2
  obtain ⟨H, Z', hZ', hcapa, hcapa', hconja⟩ := hp.exists_upperEnd_of_neg hS' D.band D.seam'
    D'.band D'.seam' Gn hta htb htn hal' htr L Z ⟨hZd, hZ0, hZ1, hZs⟩ hclass hclass' hconj
  have hdeg := fun {k' jc} hk {l} el => hp.exists_loopDegree_run_of_neg hS' D.band D.seam' D'.band
    D'.seam' Gn hta htb htn hal' htr f (k := k') (jc := jc) hk (l := l) el
  refine ⟨k, θ₁, θ₁', H, Z', f.comp ((levelOffNeg h γ T).symm : C(_, _)), ⟨by simpa using hC.neg,
    by simpa using hC'.neg, hper, hper', fun l => ?_⟩, hZ', ⟨cap, hcap, hlen, hcapa⟩,
    ⟨cap', hcap', hlen', hcapa'⟩, hconja, fun k' hk' hmin jc hk l hl el => ?_,
    fun l hl k' jc hk el => ?_, hseam, fun l h₁ h₂ => ?_⟩
  · constructor <;> rintro ⟨y, x⟩ ⟨rfl : y = _, hx⟩
    all_goals rcases uIcc_subset_uIcc_union_uIcc hx with hx' | hx'
    · exact bandDomain_mono hab le_rfl ((bandDomain_neg (h ∘ a) tb (w + ρ)).subset
        ((hedge l).1 (mk_mem_prod (mem_singleton _) hx')))
    · exact bandDomain_mono le_rfl (by linarith) ((hal l).1 (mk_mem_prod (mem_singleton _)
        (uIcc_comm (φ l) (θ l) ▸ hx')))
    · exact bandDomain_mono hab le_rfl ((bandDomain_neg (h ∘ a) tb (w + ρ)).subset
        ((hedge l).2 (mk_mem_prod (mem_singleton _) hx')))
    · exact bandDomain_mono le_rfl (by linarith) ((hal l).2 (mk_mem_prod (mem_singleton _)
        (uIcc_comm (φ' l) (θ' l) ▸ hx')))
  · obtain ⟨eln, he⟩ := hdeg hk el
    rw [he]
    exact hunit k' hk' hmin jc hk l hl eln
  · obtain ⟨eln, he⟩ := hdeg hk el
    rw [he]
    exact hone l hl k' jc hk eln
  · obtain ⟨wA, hA, hl, hr', hclassA⟩ := hpers l h₁ h₂
    exact ⟨wA, by simpa [comp_def] using hA.neg, hl, hr',
      hp.isArcClass_arc_of_neg hS' D.band D.seam' D'.band D'.seam' Gn hta htb htn hal' htr hclassA⟩

end Manifold3.SeifertIsotopy

end
