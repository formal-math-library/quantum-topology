/-
Tangles in a thickened surface moved by maps of space, and with one more closed curve.
-/
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.Homfly.EmbeddingPath

/-!
# Moves of a tangle in a thickened surface

A family of maps of space that is injective on a tangle, and the identity near its ends, moves the
tangle by an isotopy. A family of closed curves beside a tangle gives an isotopy of the tangle with
the curve added.

## Main definitions

* `RefinedNotions.CrossingCurl.curveSet L`: the points of space on the curves `L`.
* `RefinedNotions.CrossingCurl.pushCurves g L`: the curves moved by `g`.
* `RefinedNotions.CrossingCurl.addCurve L c ν`: one more closed curve.

## Main results

* `RefinedNotions.CrossingCurl.isSurfaceTangle_pushCurves`, `mk_pushCurves_eq`: tangles are moved.
* `RefinedNotions.CrossingCurl.isSurfaceTangle_addCurve`, `mk_addCurve_eq`: a closed curve beside a
  tangle is moved.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open Function Homfly Set
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {L : FramedCurves}

/-! ### The points on the curves -/

/-- The points of space on the curves. -/
def curveSet (L : FramedCurves) : Set R3 :=
  Prod.fst '' L.points

theorem arc_mem_points (L : FramedCurves) (i : Fin L.1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((L.2.2.1 i).1 t, deriv (L.2.2.1 i).1 t, (L.2.2.1 i).2 t) ∈ L.points :=
  Or.inl (mem_iUnion.2 ⟨i, t, ht, 1, 1, 0, one_pos, one_pos, by simp⟩)

theorem circle_mem_points (L : FramedCurves) (j : Fin L.2.1) (t : ℝ) :
    ((L.2.2.2 j).1 t, deriv (L.2.2.2 j).1 t, (L.2.2.2 j).2 t) ∈ L.points :=
  Or.inr (mem_iUnion.2 ⟨j, t, mem_univ _, 1, 1, 0, one_pos, one_pos, by simp⟩)

theorem arc_mem_curveSet (L : FramedCurves) (i : Fin L.1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (L.2.2.1 i).1 t ∈ curveSet L :=
  ⟨_, arc_mem_points L i ht, rfl⟩

theorem circle_mem_curveSet (L : FramedCurves) (j : Fin L.2.1) (t : ℝ) :
    (L.2.2.2 j).1 t ∈ curveSet L :=
  ⟨_, circle_mem_points L j t, rfl⟩

theorem curveSet_eq (L : FramedCurves) :
    curveSet L = (⋃ i, (L.2.2.1 i).1 '' Icc 0 1) ∪ ⋃ j, range (L.2.2.2 j).1 := by
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_))
  · rintro _ ⟨q, hq | hq, rfl⟩ <;> obtain ⟨i, t, ht, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    exacts [Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)]
  · rintro _ ⟨t, ht, rfl⟩
    exact arc_mem_curveSet L i ht
  · rintro _ ⟨t, rfl⟩
    exact circle_mem_curveSet L j t

/-- The image of a curve of period one is compact. -/
theorem isCompact_range_of_periodic {c : ℝ → R3} (hc : Continuous c) (h : Periodic c 1) :
    IsCompact (range c) := by
  rw [← h.image_Icc one_pos 0]
  exact isCompact_Icc.image hc

/-- The curves of a tangle fill a compact set. -/
theorem isCompact_curveSet (hL : IsSurfaceTangle F Qin Qout L) : IsCompact (curveSet L) := by
  rw [curveSet_eq]
  exact (isCompact_iUnion fun i => isCompact_Icc.image (hL.1 i).1.continuous).union
    (isCompact_iUnion fun j => isCompact_range_of_periodic (hL.2.1 j).1.continuous
      (hL.2.1 j).2.2.1)

/-! ### Moving a tangle -/

/-- The curves moved by the map `g`, with the fields carried by its differential. -/
def pushCurves (g : R3 → R3) (L : FramedCurves) : FramedCurves :=
  ⟨L.1, L.2.1,
    fun i => (g ∘ (L.2.2.1 i).1, fun t => fderiv ℝ g ((L.2.2.1 i).1 t) ((L.2.2.1 i).2 t)),
    fun j => (g ∘ (L.2.2.2 j).1, fun t => fderiv ℝ g ((L.2.2.2 j).1 t) ((L.2.2.2 j).2 t))⟩

/-- The framed points of a moved tangle. -/
theorem points_pushCurves {g : R3 → R3} (hL : IsSurfaceTangle F Qin Qout L)
    (hg : Differentiable ℝ g) : (pushCurves g L).points = pushPoints g '' L.points := by
  show _ ∪ _ = pushPoints g '' (_ ∪ _)
  rw [image_union, image_iUnion, image_iUnion]
  refine congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
  · exact (AnnulusLoop.image_pushPoints_framedPointsOn ((hL.1 i).1.differentiable (by simp))
      fun t _ => hg _).symm
  · exact (AnnulusLoop.image_pushPoints_framedPointsOn ((hL.2.1 j).1.differentiable (by simp))
      fun t _ => hg _).symm

/-- A map that is injective on a tangle, keeps its velocities and fields apart and is the identity
near its ends moves it to a tangle. -/
theorem isSurfaceTangle_pushCurves {g : R3 → R3} (hL : IsSurfaceTangle F Qin Qout L)
    (hg : ContDiff ℝ ∞ g) (hinj : InjOn g (curveSet L))
    (hind : ∀ q ∈ L.points,
      LinearIndependent ℝ ![fderiv ℝ g q.1 q.2.1, fderiv ℝ g q.1 q.2.2])
    (hin : ∀ p ∈ curveSet L, p ∈ thickening F → g p ∈ thickening F)
    (hend : ∀ w ∈ Qin ∪ Qout, g =ᶠ[𝓝 (onPlane w)] id) :
    IsSurfaceTangle F Qin Qout (pushCurves g L) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hfield : ∀ {γ f : ℝ → R3}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun t => fderiv ℝ g (γ t) (f t) := fun hγ hf =>
    ((hg.fderiv_right (by simp)).comp hγ).clm_apply hf
  have hvel : ∀ {γ f : ℝ → R3} {t : ℝ}, ContDiff ℝ ∞ γ → (γ t, deriv γ t, f t) ∈ L.points →
      deriv (g ∘ γ) t ≠ 0 ∧ ∀ a : ℝ, fderiv ℝ g (γ t) (f t) ≠ a • deriv (g ∘ γ) t := by
    intro γ f t hγ h
    rw [((hgd _).hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt).deriv]
    have h' := hind _ h
    have h0 := h'.ne_zero 0
    exact ⟨h0, fun a e => (LinearIndependent.pair_iff' h0).1 h' a e.symm⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL
  have hev0 : ∀ i, g =ᶠ[𝓝 ((L.2.2.1 i).1 0)] id := fun i => by
    obtain ⟨w, hw, e⟩ := h8.subset (mem_range_self i)
    exact e ▸ hend w (Or.inl hw)
  have hev1 : ∀ i, g =ᶠ[𝓝 ((L.2.2.1 i).1 1)] id := fun i => by
    obtain ⟨w, hw, e⟩ := h9.subset (mem_range_self i)
    exact e ▸ hend w (Or.inr hw)
  refine ⟨fun i => ⟨hg.comp (h1 i).1, hfield (h1 i).1 (h1 i).2.1, fun t ht =>
      hvel (h1 i).1 (arc_mem_points L i ht)⟩,
    fun j => ⟨hg.comp (h2 j).1, hfield (h2 j).1 (h2 j).2.1, (h2 j).2.2.1.comp g, fun t => ?_,
      fun t => hvel (h2 j).1 (circle_mem_points L j t)⟩,
    fun i i' t ht t' ht' e =>
      h3 i i' t ht t' ht' (hinj (arc_mem_curveSet L i ht) (arc_mem_curveSet L i' ht') e),
    fun j j' t ht t' ht' e =>
      h4 j j' t ht t' ht' (hinj (circle_mem_curveSet L j t) (circle_mem_curveSet L j' t') e),
    fun i j t ht t' e =>
      h5 i j t ht t' (hinj (arc_mem_curveSet L i ht) (circle_mem_curveSet L j t') e),
    fun i t ht => hin _ (arc_mem_curveSet L i (Ioo_subset_Icc_self ht)) (h6 i t ht),
    fun j t => hin _ (circle_mem_curveSet L j t) (h7 j t), ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · show fderiv ℝ g ((L.2.2.2 j).1 (t + 1)) ((L.2.2.2 j).2 (t + 1)) = _
    rw [(h2 j).2.2.1 t, (h2 j).2.2.2.1 t]
    rfl
  · exact Eq.trans (congrArg range (funext fun i => (hev0 i).eq_of_nhds)) h8
  · exact Eq.trans (congrArg range (funext fun i => (hev1 i).eq_of_nhds)) h9
  · show fderiv ℝ g ((L.2.2.1 i).1 0) ((L.2.2.1 i).2 0) = vertical
    rw [(hev0 i).fderiv_eq, (h10 i).1]
    simp
  · show fderiv ℝ g ((L.2.2.1 i).1 1) ((L.2.2.1 i).2 1) = vertical
    rw [(hev1 i).fderiv_eq, (h10 i).2]
    simp

/-- A tangle moved by a family of maps keeps its class. -/
theorem mk_pushCurves_eq {G : ℝ → R3 → R3} (hL : IsSurfaceTangle F Qin Qout L)
    (hG : ContDiff ℝ ∞ fun q : ℝ × R3 => G q.1 q.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsSurfaceTangle F Qin Qout (pushCurves (G u) L))
    (h0 : IsSurfaceTangle F Qin Qout (pushCurves (G 0) L))
    (h1 : IsSurfaceTangle F Qin Qout (pushCurves (G 1) L)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  have hc : ∀ {γ : ℝ → R3}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 (γ p.2) :=
    fun hγ => hG.comp (contDiff_fst.prodMk (hγ.comp contDiff_snd))
  have hf : ∀ {γ f : ℝ → R3}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (G p.1) (γ p.2) (f p.2) := fun hγ hf => by
    refine ContDiff.clm_apply (ContDiff.fderiv (f := fun p : ℝ × ℝ => G p.1) (m := ∞) ?_
      (hγ.comp contDiff_snd) le_rfl) (hf.comp contDiff_snd)
    exact hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact Quot.sound ⟨L.1, L.2.1, fun u i t => G u ((L.2.2.1 i).1 t),
    fun u i t => fderiv ℝ (G u) ((L.2.2.1 i).1 t) ((L.2.2.1 i).2 t),
    fun u j t => G u ((L.2.2.2 j).1 t),
    fun u j t => fderiv ℝ (G u) ((L.2.2.2 j).1 t) ((L.2.2.2 j).2 t),
    fun i => ⟨hc (hL.1 i).1, hf (hL.1 i).1 (hL.1 i).2.1⟩,
    fun j => ⟨hc (hL.2.1 j).1, hf (hL.2.1 j).1 (hL.2.1 j).2.1⟩, h, rfl, rfl⟩

/-! ### One more closed curve -/

/-- The curves with the closed curve `c` and the field `ν` added. -/
def addCurve (L : FramedCurves) (c ν : ℝ → R3) : FramedCurves :=
  ⟨L.1, L.2.1 + 1, L.2.2.1, Fin.cons (c, ν) L.2.2.2⟩

/-- The framed points with one more closed curve. -/
theorem points_addCurve (L : FramedCurves) (c ν : ℝ → R3) :
    (addCurve L c ν).points = L.points ∪ framedPointsOn c ν univ := by
  ext q
  simp only [FramedCurves.points, addCurve, mem_union, mem_iUnion, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  tauto

/-- A framed closed curve beside a tangle. -/
structure IsBeside (F : Set ℂ) (L : FramedCurves) (c ν : ℝ → R3) : Prop where
  contDiff : ContDiff ℝ ∞ c
  contDiff_field : ContDiff ℝ ∞ ν
  periodic : Periodic c 1
  periodic_field : Periodic ν 1
  inj : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, c t = c t' → t = t'
  indep : ∀ t, LinearIndependent ℝ ![deriv c t, ν t]
  mem : ∀ t, c t ∈ thickening F \ curveSet L

/-- A tangle with a closed curve beside it is a tangle. -/
theorem isSurfaceTangle_addCurve (hL : IsSurfaceTangle F Qin Qout L) {c ν : ℝ → R3}
    (h : IsBeside F L c ν) : IsSurfaceTangle F Qin Qout (addCurve L c ν) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL
  have hc : ∀ j t t', c t ≠ (L.2.2.2 j).1 t' := fun j t t' e =>
    (h.mem t).2 (e ▸ circle_mem_curveSet L j t')
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', (L.2.2.1 i).1 t ≠ c t' := fun i t ht t' e =>
    (h.mem t').2 (e ▸ arc_mem_curveSet L i ht)
  have hv : ∀ t, deriv c t ≠ 0 ∧ ∀ a : ℝ, ν t ≠ a • deriv c t := fun t => by
    have h0 := (h.indep t).ne_zero 0
    exact ⟨h0, fun a e => (LinearIndependent.pair_iff' h0).1 (h.indep t) a e.symm⟩
  have hs : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (L.2.2.2 j).1 t = (L.2.2.2 j').1 t' → j.succ = j'.succ ∧ t = t' := fun j j' t ht t' ht' e =>
    ⟨congrArg _ (h4 j j' t ht t' ht' e).1, (h4 j j' t ht t' ht' e).2⟩
  exact ⟨h1, Fin.cases ⟨h.contDiff, h.contDiff_field, h.periodic, h.periodic_field, hv⟩ h2, h3,
    Fin.cases (Fin.cases (fun t ht t' ht' e => ⟨rfl, h.inj t ht t' ht' e⟩)
      fun j' t _ t' _ e => absurd e (hc j' t t')) fun j => Fin.cases
        (fun t _ t' _ e => absurd e.symm (hc j t' t)) (hs j),
    fun i => Fin.cases (ha i) (h5 i), h6, Fin.cases (fun t => (h.mem t).1) h7, h8, h9, h10⟩

/-- A closed curve that moves beside a tangle gives an isotopy. -/
theorem mk_addCurve_eq (hL : IsSurfaceTangle F Qin Qout L) {C W : ℝ → ℝ → R3}
    (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2) (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsBeside F L (C u) (W u))
    (h0 : IsSurfaceTangle F Qin Qout (addCurve L (C 0) (W 0)))
    (h1 : IsSurfaceTangle F Qin Qout (addCurve L (C 1) (W 1))) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  have e : ∀ u, addCurve L (C u) (W u) = ⟨L.1, L.2.1 + 1, fun i => ((L.2.2.1 i).1, (L.2.2.1 i).2),
      fun j => ((Fin.cons (C u) (fun j => (L.2.2.2 j).1) : Fin (L.2.1 + 1) → ℝ → R3) j,
        (Fin.cons (W u) (fun j => (L.2.2.2 j).2) : Fin (L.2.1 + 1) → ℝ → R3) j)⟩ := fun u => by
    simp only [addCurve, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, Prod.mk.eta]
    exact funext (Fin.cases rfl fun j => rfl)
  refine Quot.sound ⟨L.1, L.2.1 + 1, fun _ i => (L.2.2.1 i).1, fun _ i => (L.2.2.1 i).2,
    fun u => Fin.cons (C u) fun j => (L.2.2.2 j).1, fun u => Fin.cons (W u) fun j => (L.2.2.2 j).2,
    fun i => ⟨(hL.1 i).1.comp contDiff_snd, (hL.1 i).2.1.comp contDiff_snd⟩,
    Fin.cases ⟨hC, hW⟩ fun j => ⟨(hL.2.1 j).1.comp contDiff_snd, (hL.2.1 j).2.1.comp contDiff_snd⟩,
    fun u hu => e u ▸ isSurfaceTangle_addCurve hL (h u hu), congrArg _ (e 0).symm,
    congrArg _ (e 1).symm⟩

end RefinedNotions.CrossingCurl
