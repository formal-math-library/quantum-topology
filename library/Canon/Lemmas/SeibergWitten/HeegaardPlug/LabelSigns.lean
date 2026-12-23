/-
The signs of pairs of labels in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCutoffs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnSigns

/-!
# Signs of pairs of labels exist

The generators of a Heegaard diagram and their numbers of short orbits are the labels of static ends
in a plug. So the signs of pairs of static ends give signs of pairs of labels.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStripSize.cutoff_eq_one`: the cut-off functions on the
  wide strip are one on the pages.
* `SeibergWitten.HeegaardPlug.holdsWithScale_exists_arePairSigns`: **signs of pairs of labels**, for
  fine fields.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- Points on the curves `a` with given coordinates. -/
private theorem eq_mk_of_mem_points {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {a : Fin g → Circle → S} (ha : IsCurveFamily a) {w δ : ℝ} (hδ : 0 < δ) {P : Fin g → ℂ → S}
    (hP : ∀ j, IsCollar (range (a j)) w δ (P j)) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a)) {u : Fin g → ℝ} (hu : ∀ j, P j (u j) ∈ points x) :
    x = SymmetricProductSpace.mk fun j => P j (u j) := by
  obtain ⟨p, hp, rfl⟩ := hx
  congr 1
  ext1 j
  obtain ⟨k, hk⟩ := mem_points_mk.1 (hu j)
  have h1 : P j (u j) ∈ range (a j) :=
    ((hP j).mem_iff _ (by simpa using hδ)).2 (Complex.ofReal_im _)
  have h2 : k = j := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) (hp k) (hk ▸ h1)
  rw [← hk, h2]

section Cutoff

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The cut-off functions on the wide strip are one on the pages. -/
theorem AlignedField.IsStripSize.cutoff_eq_one {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
    (hZ : N.IsStripSize s Z) (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2)
    (hμ : 0 < μ) (j : Fin g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Z.cutoff j x = 1 := by
  have h1 (i : Fin g ⊕ Fin g) : N.rayPlace s (s.right + s.room / 4) i ≤ 0 := by
    have h2 := s.hasLongRay.add_le_tubeLength
    have h3 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw
      hd (by linarith : s.right + s.room / 4 ≤ s.handle.tubeLength - 1 / 2) i).2
    have h4 := N.delay_pos hμ (by linarith) i
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hμ.le h3]) (by linarith)
  refine (StripSize.isEdgeCutoff_cutoff (hZ.exists_isEdgeCutoff h hw hd hε hμ)).eq_one ?_
  rw [hZ.p₁_eq]
  exact ⟨(h1 (.inr j)).trans hx.1, hx.2.trans (by linarith [h1 (.inl j)] :
    1 ≤ 1 - N.rayPlace s (s.right + s.room / 4) (.inl j))⟩

/-- The numbers of the wide strips of fine fields. -/
private theorem holdsWithScale_cutoff {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} s _ N => ε n ∈ Icc (0 : ℝ) (1 / 4) ∧
      μ ∈ Icc (0 : ℝ) 1 ∧ ∀ Z : StripSize g, N.IsStripSize s Z →
        (∃ η, IsEdgeCutoff Z.p₁ Z.q η) ∧ ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, Z.cutoff j x = 1 := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hε
  refine .of_forall fun K => .of_forall fun α H' _ _ => .of_forall fun _ => .of_forall fun _ => ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with μ hμ N _
  exact ⟨⟨(hA.pos_left n).le, hε.le⟩, ⟨hμ.1.le, hμ.2⟩, fun Z hZ =>
    ⟨hZ.exists_isEdgeCutoff hl hw (by linarith) (by linarith) hμ.1, fun j _ hx =>
      hZ.cutoff_eq_one hl hw (by linarith) (by linarith) hμ.1 j hx⟩⟩

end Cutoff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Signs of pairs of labels exist** for fine fields, if there are static ends. -/
theorem holdsWithScale_exists_arePairSigns (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w)
    (hE : IsCurveFamily E.upper) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s η N => ∀ {Q : DataPath Y} {r ρ},
      Nonempty (N.StripLabel Ω s n₀ Q.direction) → (Q.opposite.datum r).IsLimitLine ρ →
        ∃ σ₀ e, N.ArePairSigns Ω n₀ s η Q r ρ σ₀ e := by
  classical
  have huniq {x y : E.Generator} {u} (hx : IsEndLabel P n₀ x u) (hy : IsEndLabel P n₀ y u) :
      x = y := by
    have h1 {x : E.Generator} (hx : IsEndLabel P n₀ x u) :=
      eq_mk_of_mem_points hE hA.pos (fun j => hA.isCollar (.inl j)) x.2.2
        fun j => (hx.1 (.inl j)).1
    exact Subtype.ext ((h1 hx).trans (h1 hy).symm)
  refine (((holdsWithScale_exists_areStripSigns hA Ω n₀).and
    (holdsWithScale_keepsGreenSigns hA Ω n₀)).and (holdsWithScale_cutoff hA hw)).mono ?_
  intro n _ _ _ _ s η N h Q r ρ hN hρ
  obtain ⟨⟨hS, hσ⟩, hε, hμ, hη⟩ := h
  have : Nonempty (N.StripLabel Ω s n₀ Q.opposite.direction) := hN
  have h1 := AlignedField.exists_areStopSigns_endSign (Q := Q.opposite) (Q' := Q.opposite) (v := r)
    (r := r) (C₀ := 1) hρ hρ (fun Z hZ => hS hZ) hε hμ (fun Z hZ => (hη Z hZ).1)
    (fun Z hZ => (hη Z hZ).2) fun Z hZ _ _ _ _ _ _ hl hk hg _ _ =>
      hσ hZ (Classical.epsilon_spec (hS hZ)) hl hk hg
  refine h1.imp fun σ₀ h => h.elim fun f hf => ?_
  refine ⟨fun u v => if h : (∃ x, IsEndLabel P n₀ x u) ∧ ∃ y, IsEndLabel P n₀ y v then
    f (N.liftEnd η h.1.choose u) (N.liftEnd η h.2.choose v) else 1, _, hf, ?_⟩
  intro x u y v k hu hv
  have h1 : (∃ x, IsEndLabel P n₀ x u) ∧ ∃ y, IsEndLabel P n₀ y v := ⟨⟨x, hu⟩, y, hv⟩
  beta_reduce
  rw [dif_pos h1, huniq h1.1.choose_spec hu, huniq h1.2.choose_spec hv]
  rfl

end SeibergWitten.HeegaardPlug
