/-
Loops of parallels of a string link that lie in front of it, and the trivial string link.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.ComplementPaths
import Canon.Lemmas.GroupTheory.ExponentSum

/-!
# Longitudes of a string link that lies behind a plane

Lemmas for the tests of `TangleB.IsStringLink.IsZeroFramedLongitudeWord`: the loop of a parallel
in front of a string link that lies in the half space `y ≥ 0` is trivial in its group, and the
vertical strands have straight parallels.
-/

open Set unitInterval

noncomputable section

namespace TangleB

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- The value of the meridians on a letter is the class of the meridian loop. -/
@[simp]
theorem meridianHom_of (hL : L.IsStringLink p) (i : Fin n) :
    hL.meridianHom (FreeGroup.of i) = MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.meridianLoop i))) := by
  simp [meridianHom]

/-- The meridians carry each term of the lower central series of the free group into the same
term of the lower central series of the group of the string link. -/
theorem meridianHom_mem_lowerCentralSeries (hL : L.IsStringLink p) {k : ℕ}
    {u : FreeGroup (Fin n)} (hu : u ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k) :
    hL.meridianHom u ∈
      (⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ).lowerCentralSeries k :=
  Subgroup.map_top_lowerCentralSeries_le hL.meridianHom k (Subgroup.mem_map_of_mem _ hu)

/-- The loop of a parallel that lies in front of the plane `y = 0` lies in front of it. -/
theorem longitudeLoop_snd_neg (hL : L.IsStringLink p) (hc : L.IsParallel p j d c)
    (hneg : ∀ t, (c t).2.1 < 0) (t : I) :
    ((hL.longitudeLoop hc t : L.complement) : ℝ × ℝ × ℝ).2.1 < 0 := by
  have hd := hc.1
  have hd1 := hc.2.1
  have hmem := mem_range_self (f := hL.longitudeLoop hc) t
  change _ ∈ range (Path.trans _ (Path.trans _ (Path.trans _ _))) at hmem
  have key : ∀ {X : Type} [TopologicalSpace X] {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c)
      (x : X), x ∈ range (γ₁.trans γ₂) → x ∈ range γ₁ ∨ x ∈ range γ₂ := fun γ₁ γ₂ x hx =>
    (Set.ext_iff.1 (Path.trans_range γ₁ γ₂) x).1 hx
  rcases key _ _ _ hmem with ⟨s, hs⟩ | hmem
  · rw [← hs]
    show (1 - (s : ℝ)) * (-1) + s * (-d) < 0
    nlinarith [s.2.1, s.2.2]
  rcases key _ _ _ hmem with ⟨s, hs⟩ | hmem
  · rw [← hs]
    exact hneg s
  rcases key _ _ _ hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    show (1 - (s : ℝ)) * (-d) + s * (-1) < 0
    nlinarith [s.2.1, s.2.2]
  · rw [← hs]
    show (1 - (s : ℝ)) * (-1) + s * (-1) < 0
    nlinarith [s.2.1, s.2.2]

/-- If a string link lies in the half space `y ≥ 0`, the loop of a parallel that lies in front
of the plane `y = 0` is trivial in the group of the string link. -/
theorem fromPath_longitudeLoop_eq_one (hL : L.IsStringLink p) (hc : L.IsParallel p j d c)
    (hneg : ∀ t, (c t).2.1 < 0) (hcar : ∀ q ∈ L.carrier, 0 ≤ q.2.1) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)) = 1 := by
  have hw : L.width = 1 := hL.1
  have hh := L.height_pos
  have hO : ((L.width / 2, -1, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩, ⟨le_refl _, by norm_num⟩, hh.le, le_refl _⟩
  have key : (hL.longitudeLoop hc).Homotopic (Path.refl _) := by
    refine homotopic_refl_of_segPoint_mem _ fun t s => ⟨?_, fun hmem => ?_⟩
    · exact segPoint_mem_box (hL.longitudeLoop hc t).2.1 hO s.2
    · have h1 := hcar _ hmem
      have h2 := hL.longitudeLoop_snd_neg hc hneg t
      have h3 : (segPoint ((hL.longitudeLoop hc t : L.complement) : ℝ × ℝ × ℝ)
          (L.basePoint : ℝ × ℝ × ℝ) s).2.1 =
          (1 - (s : ℝ)) * ((hL.longitudeLoop hc t : L.complement) : ℝ × ℝ × ℝ).2.1 + s * (-1) :=
        rfl
      rw [h3] at h1
      have h4 : (1 - (s : ℝ)) * ((hL.longitudeLoop hc t : L.complement) : ℝ × ℝ × ℝ).2.1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s.2.2) h2.le
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · rw [← h0] at h1
        linarith
      · linarith
  rw [FundamentalGroup.one_def]
  exact Path.Homotopic.Quotient.eq.2 key

end IsStringLink

section Vertical

variable {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ) (hp : Function.Injective p)
  (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)

/-- The vertical segment at the distance `d` in front of a vertical strand is a parallel of the
strand. -/
theorem isParallel_verticalStrands (j : Fin n) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (verticalStrands 1 h one_pos hh p hp hpw).IsParallel p j d
      ⟨fun t : I => (p j, -d, h * (1 - t)), by fun_prop⟩ := by
  refine ⟨hd, hd1, ⟨fun q : I × I => (p j, -(q.1 * d), h * (1 - q.2)), by fun_prop⟩,
    fun t => ?_, fun t => ?_, fun s => ⟨?_, ?_⟩, fun s t hs => ?_⟩
  · simp [verticalStrands_arc]
  · simp
  · simp
  · simp
  · refine (mem_complement_verticalStrands_iff h hh p hp hpw).2 ⟨⟨⟨(hpw j).1.le, (hpw j).2.le⟩,
      ⟨?_, ?_⟩, ?_, ?_⟩, fun hn => ?_⟩
    · show -1 ≤ -((s : ℝ) * d)
      nlinarith [s.2.1, s.2.2]
    · show -((s : ℝ) * d) ≤ 1
      nlinarith [s.2.1, s.2.2]
    · show 0 ≤ h * (1 - (t : ℝ))
      nlinarith [t.2.1, t.2.2]
    · show h * (1 - (t : ℝ)) ≤ h
      nlinarith [t.2.1, t.2.2]
    · have h0 : -((s : ℝ) * d) = 0 := hn.1
      have : 0 < (s : ℝ) * d := mul_pos hs hd
      linarith

end Vertical

end TangleB
