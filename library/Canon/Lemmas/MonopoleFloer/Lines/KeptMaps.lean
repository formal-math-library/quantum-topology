/-
Maps there and back between near data whose allowed pairs are kept.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearHillMaps
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps

/-!
# Maps there and back between changed data

If near equations keep the allowed pairs of some data near one time of a path, then the continuation
maps between these data lead there and back, up to signs and homotopies.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_keeps_of_isFlat`: moving cylinders keep the allowed
  pairs, on the other side of an isomorphism, too.
* `FurtherProofs.MonopoleKnot.DataPath.exists_keepsJoints_of_keepsNear`: joined cylinders keep
  them.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isFactored_of_keepsNear`
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsMapOf Keeps)

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {P : DataPath Y T} {s s' s'' t : T} {ρ : ℝ} {n : ℕ}

theorem KeepsNear.of_le {c : (P.datum s).Change} {c' : (P.datum s').Change} {m : ℕ}
    (h : P.KeepsNear t ρ n c c') (hm : m ≤ n) : P.KeepsNear t ρ m c c' := by
  intro L hL Q hQ hn
  exact h hL hQ (hn.mono le_rfl hm)

variable [MeasurableSpace Y] [BorelSpace Y]

private theorem KeepsNear.keeps {c : (P.datum s).Change} {c' : (P.datum s').Change}
    (h : P.KeepsNear t ρ n c c') {L : TimeLine s s'} {m : ℕ} (hL : L.IsSlow t ρ m)
    {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {Q : (P.line L).Family Unit}
    (hQ : Q.metric () = 1) (hn : P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ())) :
    Keeps (N := hr.counted d) (N' := hr'.counted d') ((P.toLine L).change c c').ends univ
      (Q.equation ()) where
  mem_allowed {v x} hv hvx hx hA :=
    h (fun τ => ⟨hL.norm_sub_le τ, hL.norm_deriv_le τ⟩) hQ hn () v x hv hvx hx (by
      rintro (k | k) hk
      · exact hA
      · exact absurd hk (by norm_num)) (.inr ())
  mem _ _ _ := trivial

/-- Near equations with one more small form keep the allowed pairs. -/
private theorem exists_keeps_add (P : DataPath Y T) (t : T) (k : ℕ) (hρ : 0 < ρ) : ∃ δ > 0, δ ≤ ρ ∧
    ∀ {s s'} {L : TimeLine s s'} {m}, L.IsSlow t δ m → ∀ {c : (P.datum s).Change}
      {c' : (P.datum s').Change} {n : ℕ}, P.KeepsNear t ρ (n + k) c c' →
        ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {Q : (P.line L).Family Unit},
        Q.metric () = 1 → P.IsNearTerm L c.perturbation c'.perturbation δ n (Q.term ()) →
        ∀ {ζ : ℝ × Y → PairSpace} {u : Fin k → ℝ}, (P.line L).IsForm ζ →
          tsupport ζ ⊆ (⋃ i, Icc (u i) (u i + 1)) ×ˢ univ → (∀ x, ‖ζ x‖ ≤ δ) →
          Keeps (N := hr.counted d) (N' := hr'.counted d') ((P.toLine L).change c c').ends univ
            ((Q.equation ()).add fun _ => ζ) := by
  obtain ⟨δ, hδ, h⟩ := P.exists_isNearTerm_add_of_subset (Λ := Unit) t k (half_pos hρ)
  have e1 : min (ρ / 2) δ ≤ ρ := (min_le_left _ _).trans (half_le_self hρ.le)
  have e2 : min (ρ / 2) δ ≤ δ := min_le_right _ _
  refine ⟨min (ρ / 2) δ, lt_min (half_pos hρ) hδ, e1, ?_⟩
  intro s s' L m hL c c' n hk hr d hr' d' Q hQ hn ζ u hζ hu hζδ
  have h1 := h (fun τ => (hL.norm_sub_le τ).trans e2) hn hζ hu fun x => (hζδ x).trans e2
  have h2 (v x) : (Q.addForm (contDiff_const (c := 1)) hζ).term () v x = Q.term () v x + ζ x :=
    (Q.addForm_term contDiff_const hζ () v x).trans (by rw [one_smul])
  have h3 : ((Q.equation ()).add fun _ => ζ) =
      (Q.addForm (contDiff_const (c := 1)) hζ).equation () :=
    congrArg (Equation.mk _) (funext₂ fun v x => (h2 v x).symm)
  rw [h3]
  refine hk.keeps (hL.mono e1) hQ ?_
  rw [funext₂ h2]
  exact h1.mono (by linarith [min_le_left (ρ / 2) δ]) le_rfl

/-- Equations on moving cylinders keep the allowed pairs. -/
theorem exists_keeps_equation (P : DataPath Y T) (t : T) {m : ℕ} (hm : 0 < m) (hρ : 0 < ρ) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ {s s'} {L : TimeLine s s'}, 2 * L.bound ≤ m → ∀ {j}, L.IsSlow t δ j →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.KeepsNear t ρ (j + 2 + m) c c' →
        P.IsNearChange δ c → P.IsNearChange δ c' →
        ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {ζ : ℝ × Y → PairSpace},
          (P.line L).IsForm ζ → tsupport ζ ⊆ (P.toLine L).core → (∀ x, ‖ζ x‖ ≤ δ) →
          let V := (P.toLine L).change c c'
          Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends univ
            ((V.equation 1).add fun _ => ζ) := by
  obtain ⟨δ, hδ, hδρ, h⟩ := exists_keeps_add P t m hρ
  refine ⟨δ, hδ, hδρ, ?_⟩
  intro s s' L hLm j hL c c' hk hc hc' hr d hr' d' ζ hζ hζs hζδ V
  obtain ⟨Q, -, -, -, hQ⟩ := SpincBundle.Ends.exists_equation_eq V.ends V.isForm_base
  have h1 : Q.equation () = V.equation 1 := hQ
  have h2 := isNearTerm_equation hL hc hc'
  rw [← h1] at h2 ⊢
  exact h hL hk hr d hr' d' (congrArg Equation.metric h1) h2 hζ
    (hζs.trans (prod_mono_left (Icc_subset_iUnion (by
      show L.bound - -L.bound ≤ m
      linarith) hm))) hζδ

/-- Equations on the other side of an isomorphism keep the allowed pairs. -/
theorem exists_keeps_of_isFlat (P : DataPath Y T) (t : T) {m : ℕ} (hm : 0 < m) (hρ : 0 < ρ) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ {s s'} {L L' : TimeLine s s'}, L'.bound = L.bound → 2 * L.bound ≤ m →
      ∀ {j}, L'.IsSlow t δ j → ∀ {F : (P.line L').Transport (P.line L)} {θ ζ₀},
        (∀ x, F.map x = x) → F.IsFlat (P.toLine L').cylinders (P.toLine L).cylinders θ →
        (∀ x, F.value x ((P.toLine L).base x + ζ₀ x) = (P.toLine L').base x) →
        ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.KeepsNear t ρ (j + 2 + m) c c' →
          P.IsNearChange δ c → P.IsNearChange δ c' →
          ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {ζ : ℝ × Y → PairSpace},
            (P.line L).IsForm ζ → tsupport ζ ⊆ (P.toLine L).core → (∀ x, ‖ζ x‖ ≤ δ) →
            let V := (P.toLine L).change c c'
            Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends univ
              ((V.equation F.metric).add fun _ => ζ₀ + ζ) := by
  obtain ⟨δ, hδ, hδρ, h⟩ := exists_keeps_equation P t hm hρ
  refine ⟨δ, hδ, hδρ, ?_⟩
  intro s s' L L' hb hLm j hL' F θ ζ₀ hFx hF hF₀ c c' hk hc hc' hr d hr' d' ζ hζ hζs hζδ V
  obtain ⟨θ', hF'⟩ := SliceDatum.Line.exists_isFlat_change (V := P.toLine L') (V' := P.toLine L)
    hF c c'
  have h0 (x) : F.value x ((P.toLine L).base (F.map x) + ζ₀ (F.map x)) = (P.toLine L').base x := by
    rw [hFx]
    exact hF₀ x
  have h1 := (SliceDatum.Line.relates_equation (N := hr.counted d) (N' := hr'.counted d')
    (V := (P.toLine L').change c c') (V' := V) hF' h0).add 1 ζ
  have h2 : ((V.equation F.metric).add fun _ => ζ₀ + ζ) =
      ((V.equation F.metric).add fun _ => ζ₀).add fun _ => (1 : ℝ) • ζ :=
    congrArg (Equation.mk _) (funext₂ fun v x => by
      rw [one_smul]
      exact (add_assoc _ _ _).symm)
  rw [h2]
  refine hF'.keeps h1 ?_
  rw [one_smul]
  have h4 (x : ℝ × Y) (p : PairSpace) : ‖F.value x p‖ = ‖p‖ :=
    ((turnIsometry (F.phase x)).norm_map _).trans ((F.rotation.target (F.map x)).norm_map p)
  have h5 : Function.support (fun x => F.value x (ζ (F.map x))) ⊆ Function.support ζ :=
    fun x hx h => hx ((congrArg (F.value x) ((congrArg ζ (hFx x)).trans h)).trans (map_zero _))
  refine h (L := L') (hb ▸ hLm) hL' hk hc hc' hr d hr' d' (F.isForm_value_iff.2 hζ)
    ((closure_mono h5).trans (hζs.trans ?_)) fun x => (h4 x _).trans_le (hζδ _)
  show Icc (-L.bound) L.bound ×ˢ univ ⊆ Icc (-L'.bound) L'.bound ×ˢ univ
  rw [hb]

/-- Constant cylinders keep the allowed pairs. -/
theorem KeepsNear.keeps_cylinder {c : (P.datum s).Change} {hr : c.datum.IsRegular} {d}
    {X : (hr.counted d).Enlargement} (h : P.KeepsNear t ρ n c (c.enlarge X)) {L : TimeLine s s}
    (hL : ∀ τ, L.toFun τ = s) (hs : ‖s - t‖ ≤ ρ) (hc : P.IsNearChange ρ c)
    (hc' : IsTame c.datum.isLocalFrameOn c.datum.field fun _ => (P.form s, 0)) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ t, γ t ∈ Icc 0 1) {b : ℝ} (hγb : ∀ t, b < |t| → γ t = 1)
    (hb : 2 * b ≤ n) : Keeps (N := hr.counted d) (N' := X.datum)
      ((P.toLine L).change c (c.enlarge X)).ends univ
        ((P.isCylinder_toLine hL c).equation (D := c.datum) hc' γ) := by
  let V := (P.toLine L).change c (c.enlarge X)
  let W : V.bundle.Continuation (hr.counted d) (hr.counted d) := ((P.toLine L).change c c).ends
  have hj : SpincBundle.Cobordism.IsCylinder W fun _ => OpenPartialHomeomorph.refl (ℝ × Y) :=
    P.isCylinder_toLine hL c
  obtain ⟨C, -, -, h1, -⟩ := hj.exists_start (D := c.datum) hc' hγ hγb
    (SpincBundle.isForm_zero (S := V.bundle))
  let Q : V.bundle.Family Unit := C.comp (f := fun _ : Unit => ((), 1)) contDiff_const
  have h2 : Q.equation () = hj.equation (D := c.datum) hc' γ :=
    (h1 1 (by norm_num)).trans (congrArg (Equation.mk _) (funext fun _ => add_zero _))
  have h3 : P.IsNearTerm L c.perturbation c.perturbation ρ n (Q.equation ()).term := by
    rw [h2]
    exact isNearTerm_cylinder hL hc hc' hj hγ hγ1 hγb hb
  have h4 := h.keeps (L.isSlow_of_eq hL hs) (hr := hr) (d := d) (hr' := X.isRegular) (d' := d)
    (Q := Q) (congrArg Equation.metric h2) h3
  exact h2 ▸ h4

/-- Joined moving cylinders keep the allowed pairs. -/
theorem exists_keepsJoints_of_keepsNear (P : DataPath Y T) (t : T) (m : ℕ) (hρ : 0 < ρ) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ {s s' s''} {L : TimeLine s s'} {L' : TimeLine s' s''}, 2 * L.bound ≤ m →
      2 * L'.bound ≤ m → L.IsSlow t δ m → L'.IsSlow t δ m → ∀ {c : (P.datum s).Change}
        {c' : (P.datum s').Change} {c'' : (P.datum s'').Change}, P.IsNearChange δ c →
        P.IsNearChange δ c' → P.IsNearChange δ c'' → P.KeepsNear t ρ (m + m + 5 + (m + m)) c c'' →
        ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' (hr'' : c''.datum.IsRegular) d''
          (hc : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)) {B B'},
          let V := (P.toLine L).change c c'
          let V' := (P.toLine L').change c' c''
          V.bundle.IsFormRange V.core B → V'.bundle.IsFormRange V'.core B' →
          (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ δ) → (∀ ζ ∈ B', ∀ x, ‖ζ x‖ ≤ δ) → ∀ {r b : ℝ}, 0 < r →
            SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
              (N'' := hr''.counted d'') V V' univ hc B B' r b := by
  obtain ⟨δ, hδ, hδρ, h⟩ := exists_keeps_add P t (m + m) hρ
  refine ⟨δ / 2, half_pos hδ, by linarith, ?_⟩
  intro s s' s'' L L' hm hm' hL hL' c c' c'' hn hn' hn'' hk hr d hr' d' hr'' d'' hc B B' V V' hB hB'
    hBδ hBδ' r b hr0 J hJ a ha u hu ζ hζ
  have hJ0 : 0 < J.radius := hr0.trans_le hJ
  let J₀ : V.Joint V' := (P.joint L L' hJ0).change c c' c''
  obtain ⟨F, θ, hF, hFe, hFB⟩ := J.exists_isFlat J₀ rfl
  refine SpincBundle.Transport.IsFlat.keeps (N := hr.counted d) (N' := hr''.counted d'') hF
    ((hFe hc (J.weight a u)).add 2 ζ) ?_
  have hζ' := hFB ζ hζ
  obtain ⟨Z, -, -, hZe, -⟩ := J₀.exists_weightFamily hc ha.1
  obtain ⟨k, h4⟩ := exists_tsupport_subset hm hm' hJ0 hB hB' hζ'
  have h5 := isNearTerm_joint hL hL' hJ0 hn hn' hn'' hc ha.1 hu
  have h6 : Z.equation u = J₀.equation hc (J.weight a u) := hZe u
  have h7 : P.IsNearTerm (L.joint L' hJ0) c.perturbation c''.perturbation δ (m + m + 5)
      (Z.equation u).term := by
    rw [h6]
    exact h5.mono (half_le_self hδ.le) le_rfl
  have h8 := h (L := L.joint L' hJ0) ((hL.joint hJ0 hL').mono (half_le_self hδ.le)) hk hr d hr'' d''
    (Q := Z.comp (f := fun _ : Unit => u) contDiff_const) (congrArg Equation.metric h6) h7
    (hζ'.1.const_smul 2) h4 fun x => by
      have h9 := J₀.norm_le_of_mem_forms hBδ hBδ' hζ' x
      rw [Pi.smul_apply, norm_smul, Real.norm_two]
      linarith
  exact h6 ▸ h8

/-- There and back, if near equations keep the allowed pairs. -/
private theorem exists_areHomotopic_of_keepsNear (P : DataPath Y T) (t : T) {η : ℝ} (hη : 0 < η)
    (hρ : 0 < ρ) : ∃ δ > 0, ∀ {s s'} {L : TimeLine s s'} {L' : TimeLine s' s}, L.bound = 1 →
      L'.bound = 1 → L.IsSlow t δ 1 → L'.IsSlow t δ 1 → ∀ {c : (P.datum s).Change}
        {c' : (P.datum s').Change}, P.IsNearChange δ c → P.IsNearChange δ c' →
        HasFlatConnection c.datum.isLocalFrameOn c.datum.field ∨ c.allowed = univ →
        ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
          {X : (hr.counted d).Enlargement}, P.KeepsNear t ρ 136 c (c.enlarge X) →
          let V := (P.toLine L).change c c'
          let V' := (P.toLine L').change c' (c.enlarge X)
          ∀ {B B'}, V.bundle.IsFormRange V.core B → V'.bundle.IsFormRange V'.core B' →
            (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ δ) → (∀ ζ ∈ B', ∀ x, ‖ζ x‖ ≤ δ) → ∀ {F G},
              IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
                {ζ | (2 : ℝ) • ζ ∈ B} F → IsMapOf (N := hr'.counted d') (N' := X.datum) V'.ends
                  (V'.equation 1) {ζ | (2 : ℝ) • ζ ∈ B'} G → ∃ χ : ℤˣ, CountedDatum.AreHomotopic
                    {p | (hr.counted d).IsNext X.datum.toSliceDatum 1 η p.1 p.2} X.map
                      (χ • G ∘ₗ F) := by
  obtain ⟨ρ₁, hρ₁, hρ₁', h₁⟩ := exists_keepsJoints_of_keepsNear P t 2 hρ
  obtain ⟨ρ₂, hρ₂, hρ₂', h₂⟩ := exists_keeps_of_isFlat P t (m := 92) (by norm_num) hρ
  obtain ⟨δ, hδ, hδρ, h⟩ := (P.isWideControl_isNext t).exists_areHomotopic_comp hη
    (show 0 < min ρ₁ (ρ₂ / 2) by positivity)
  have e1 : δ ≤ ρ₁ := hδρ.trans (min_le_left _ _)
  have e2 : 2 * δ ≤ ρ₂ := by linarith [hδρ.trans (min_le_right _ _)]
  refine ⟨δ, hδ, ?_⟩
  intro s s' L L' hL1 hL1' hL hL' c c' hc hc' hf hr d hr' d' X hk V V' B B' hB hB' hBδ hBδ' F G
    hF hG
  obtain ⟨K, hK, Q, β, hKb, hQ, hQk, hβ, hβ1, hβb, h⟩ := h hL1 hL1' hL hL'
  have hX : (c.enlarge X).datum.IsRegular := X.isRegular
  have hs : ‖s - t‖ ≤ δ := by
    simpa [L.eq_left (-L.bound - 1) (by linarith)] using hL.norm_sub_le (-L.bound - 1)
  let V₀ := (P.toLine K).change c (c.enlarge X)
  refine h hc hc' hf (hr := hr) (d := d) (hr' := hr') (d' := d') (X := X) (hc := P.isTame s)
    (hc' := P.isTame s') hB hB' (V₀.bundle.isFormRange_norm_le V₀.core hδ) hBδ hBδ'
    (fun ζ hζ => hζ.2.2) ?_ (fun l hl => ⟨fun ζ hζ => ?_, ?_⟩) hF hG
  · exact h₁ (by norm_num [hL1]) (by norm_num [hL1']) ((hL.mono e1).of_le one_le_two)
      ((hL'.mono e1).of_le one_le_two) (hc.mono e1) (hc'.mono e1) (c'' := c.enlarge X) (hc.mono e1)
      (hk.of_le (by norm_num)) hr d hr' d' hX d (P.isTame s') hB hB'
      (fun ζ hζ x => (hBδ ζ hζ x).trans e1) (fun ζ hζ x => (hBδ' ζ hζ x).trans e1) (by norm_num)
  · obtain ⟨k, hkb, hks, E, θ, hE, hEx, hEθ, hEb⟩ := hQk l hl
    have h3 := h₂ (L := K) (L' := k) hkb (by norm_num [hKb]) (hks.mono (by linarith)) hEx hEθ hEb
      (c := c) (c' := c.enlarge X) (hk.of_le (by norm_num)) (hc.mono (by linarith))
      (hc.mono (by linarith)) hr d hX d (ζ := (2 : ℝ) • ζ) (hζ.1.const_smul 2)
      ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans hζ.2.1)
      fun x => (norm_smul (2 : ℝ) (ζ x)).trans_le
        ((mul_le_mul_of_nonneg_left (hζ.2.2 x) (norm_nonneg _)).trans (by simpa using e2))
    rw [hE] at h3
    exact h3
  · refine hk.keeps_cylinder hK (hs.trans (e1.trans hρ₁')) (hc.mono (e1.trans hρ₁')) (P.isTame s)
      ((contDiff_const (c := 1 - l)).add (contDiff_const.mul hβ)) (fun τ => ?_) (b := 68)
      (fun τ hτ => ?_) (by norm_num)
    · have h4 := hβ1 τ
      constructor <;> nlinarith [h4.1, h4.2, hl.1, hl.2]
    · rw [hβb τ hτ]
      ring

/-- **There and back**, if near equations keep the allowed pairs. -/
theorem exists_isFactored_of_keepsNear (P : DataPath Y T) (t : T) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ ρ₀ > 0, ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'} {L' : TimeLine s' s}, L.bound = 1 →
      L'.bound = 1 → L.IsSlow t ρ 1 → L'.IsSlow t ρ 1 → ∀ {c : (P.datum s).Change}
        {c' : (P.datum s').Change}, P.IsNearChange ρ c → P.IsNearChange ρ c' →
        HasFlatConnection c.datum.isLocalFrameOn c.datum.field ∧
            HasFlatConnection c'.datum.isLocalFrameOn c'.datum.field ∨
          c.allowed = univ ∧ c'.allowed = univ →
        ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
          {X : (hr.counted d).Enlargement} {X' : (hr'.counted d').Enlargement},
          P.KeepsNear t ρ₀ n c c' → P.KeepsNear t ρ₀ n c' (c.enlarge X) →
          P.KeepsNear t ρ₀ n c (c.enlarge X) → P.KeepsNear t ρ₀ n (c.enlarge X) (c'.enlarge X') →
          P.KeepsNear t ρ₀ n c' (c'.enlarge X') →
          let V := (P.toLine L).change c c'
          ∀ {B}, V.bundle.IsFormRange V.core B → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) →
            (∀ ζ ∈ B, Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends univ
              ((V.equation 1).add fun _ => ζ)) ∧
            ∀ {F}, IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1) B F →
              ∃ G F' H H', X.IsFactored (hr'.counted d') η F G H ∧
                X'.IsFactored X.datum η G F' H' := by
  refine ⟨136, fun ρ₀ hρ₀ => ?_⟩
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_areHomotopic_of_keepsNear P t hη hρ₀
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_isFactored t hη
  obtain ⟨ρ₃, hρ₃, -, h₃⟩ := exists_keeps_equation P t two_pos hρ₀
  obtain ⟨ρ, hρ, e1, e2, e3⟩ : ∃ ρ > 0, 2 * ρ ≤ ρ₁ ∧ 2 * ρ ≤ ρ₂ ∧ 4 * ρ ≤ ρ₃ :=
    ⟨min (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 4)), by positivity,
      by linarith [min_le_left (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 4))],
      by linarith [(min_le_right (ρ₁ / 2) _).trans (min_le_left (ρ₂ / 2) (ρ₃ / 4))],
      by linarith [(min_le_right (ρ₁ / 2) _).trans (min_le_right (ρ₂ / 2) (ρ₃ / 4))]⟩
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L L' hL1 hL1' hL hL' c c' hc hc' hf hr d hr' d' X X' k₁ k₂ k₃ k₄ k₅ V B hB hBρ
  have hX : (c.enlarge X).datum.IsRegular := X.isRegular
  have hX' : (c'.enlarge X').datum.IsRegular := X'.isRegular
  have hL2 : 2 * L.bound ≤ (2 : ℕ) := by norm_num [hL1]
  have hL2' : 2 * L'.bound ≤ (2 : ℕ) := by norm_num [hL1']
  refine ⟨fun ζ hζ => h₃ hL2 (hL.mono (by linarith)) (k₁.of_le (by norm_num))
    (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d' (hB.isForm hζ)
    (hB.tsupport_subset hζ) fun x => (hBρ ζ hζ x).trans (by linarith), fun {F} hF => ?_⟩
  let V' := (P.toLine L').change c' (c.enlarge X)
  let V'' := (P.toLine L).change (c.enlarge X) (c'.enlarge X')
  have h0 : 0 < 2 * ρ := by positivity
  have hA := V.bundle.isFormRange_norm_le V.core h0
  have hA' := V'.bundle.isFormRange_norm_le V'.core h0
  have hA'' := V''.bundle.isFormRange_norm_le V''.core h0
  have h2 {ζ : ℝ × Y → PairSpace} {b : ℝ} (h : ∀ x, ‖ζ x‖ ≤ b) (x) : ‖((2 : ℝ) • ζ) x‖ ≤ 2 * b := by
    rw [Pi.smul_apply, norm_smul, Real.norm_two]
    linarith [h x]
  obtain ⟨G, hG⟩ := SliceDatum.Line.exists_isMapOf (N := hr'.counted d') (N' := hX.counted d)
    (C := univ) (V := V') hA' fun ζ hζ => h₃ hL2' (hL'.mono (by linarith)) (k₂.of_le (by norm_num))
      (hc'.mono (by linarith)) (c' := c.enlarge X) (hc.mono (by linarith)) hr' d' hX d
      (hζ.1.const_smul 2) ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans hζ.2.1)
      fun x => (h2 hζ.2.2 x).trans (by linarith)
  obtain ⟨F', hF'⟩ := SliceDatum.Line.exists_isMapOf (N := hX.counted d) (N' := hX'.counted d')
    (C := univ) (V := V'') hA'' fun ζ hζ => h₃ hL2 (hL.mono (by linarith)) (k₄.of_le (by norm_num))
      (c := c.enlarge X) (hc.mono (by linarith)) (c' := c'.enlarge X') (hc'.mono (by linarith)) hX d
      hX' d' (hζ.1.const_smul 2)
      ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans hζ.2.1)
      fun x => (h2 hζ.2.2 x).trans (by linarith)
  have hF₁ : IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
      {ζ | (2 : ℝ) • ζ ∈ {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ 2 * ρ}} F :=
    hF.mono fun ζ hζ => ⟨(hB.isForm hζ).const_smul 2,
      (closure_mono (Function.support_const_smul_subset 2 ζ)).trans (hB.tsupport_subset hζ),
      h2 (hBρ ζ hζ)⟩
  obtain ⟨χ, hχ⟩ := h₁ hL1 hL1' (hL.mono (by linarith)) (hL'.mono (by linarith))
    (hc.mono (by linarith)) (hc'.mono (by linarith)) (hf.imp And.left And.left) (hr := hr) (d := d)
    (hr' := hr') (d' := d') (X := X) k₃ hA hA' (fun ζ hζ x => (hζ.2.2 x).trans e1)
    (fun ζ hζ x => (hζ.2.2 x).trans e1) hF₁ hG
  obtain ⟨χ', hχ'⟩ := h₁ hL1' hL1 (hL'.mono (by linarith)) (hL.mono (by linarith)) (c := c')
    (c' := c.enlarge X) (hc'.mono (by linarith)) (hc.mono (by linarith))
    (hf.imp And.right And.right) (hr := hr') (d := d') (hr' := hX) (d' := d) (X := X') k₅ hA' hA''
    (fun ζ hζ x => (hζ.2.2 x).trans e1) (fun ζ hζ x => (hζ.2.2 x).trans e1) hG hF'
  exact h₂ hL1 hL1' (hL.mono (by linarith)) (hL'.mono (by linarith)) (hc.mono (by linarith))
    (hc'.mono (by linarith)) (hr := hr) (d := d) (hr' := hr') (d' := d') (X := X) (X' := X') hA hA'
    hA'' (fun ζ hζ x => (hζ.2.2 x).trans e2) (fun ζ hζ x => (hζ.2.2 x).trans e2)
    (fun ζ hζ x => (hζ.2.2 x).trans e2) hF₁ hG hF' hχ hχ'

end DataPath

end FurtherProofs.MonopoleKnot
