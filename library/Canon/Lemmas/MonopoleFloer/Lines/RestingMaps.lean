/-
The maps of moving cylinders that do not move.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ComplexPairs
import Canon.Lemmas.MonopoleFloer.Lines.NearMaps
import Canon.Lemmas.MonopoleFloer.Lines.RestingInverse
import Canon.Lemmas.MonopoleFloer.Lines.SignedComposite

/-!
# The maps of resting lines

If all pairs are allowed, then the continuation map of a moving cylinder that does not move is the
identity up to a homotopy and its complex sign, for all classes of spin-c structures.  Indeed it is
invertible up to homotopy, and both its square and its third power are the map of the same longer
cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.AreHomotopic.id_smul`: invertible maps whose square
  and third power belong to one map.
* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_areHomotopic_of_allowed`: resting
  lines.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsComplexSign IsMapOf)

namespace CountedDatum.AreHomotopic

variable {N : CountedDatum} {r : ℤ → ℝ → N.CriticalClass → N.CriticalClass → Prop}
  (hm : ∀ {j a b} {e e' : ℝ}, e ≤ e' → r j e a b → r j e' a b)
  (ht : ∀ {j j' a b c} {e e' : ℝ}, r j e a b → r j' e' b c → r (j + j') (e + e') a c)

include hm in
private theorem mono' {f g : Module.End ℤ (N.CriticalClass →₀ ℤ)} {e e' : ℝ} (he : e ≤ e')
    (h : AreHomotopic {p | r 1 e p.1 p.2} f g) : AreHomotopic {p | r 1 e' p.1 p.2} f g := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, hk, fun a b hab => hm he (hr a b hab)⟩

include ht in
private theorem comp_left {f g k : Module.End ℤ (N.CriticalClass →₀ ℤ)} {e e' : ℝ}
    (h : AreHomotopic {p | r 1 e p.1 p.2} f g) (hk : k ∘ₗ N.differential = N.differential ∘ₗ k)
    (hr : ∀ a b, k (.single a 1) b ≠ 0 → r 0 e' a b) :
    AreHomotopic {p | r 1 (e + e') p.1 p.2} (k ∘ₗ f) (k ∘ₗ g) := by
  obtain ⟨i, hi, hri⟩ := h
  refine ⟨k ∘ₗ i, ?_, fun a c hac => ?_⟩
  · rw [← LinearMap.comp_sub, hi, LinearMap.comp_add, ← LinearMap.comp_assoc _ N.differential k, hk]
    rfl
  · obtain ⟨b, h1, h2⟩ := exists_ne_zero_of_comp hac
    simpa using ht (hri a b h1) (hr b c h2)

include ht in
private theorem comp_right {f g k : Module.End ℤ (N.CriticalClass →₀ ℤ)} {e e' : ℝ}
    (h : AreHomotopic {p | r 1 e p.1 p.2} f g) (hk : k ∘ₗ N.differential = N.differential ∘ₗ k)
    (hr : ∀ a b, k (.single a 1) b ≠ 0 → r 0 e' a b) :
    AreHomotopic {p | r 1 (e + e') p.1 p.2} (f ∘ₗ k) (g ∘ₗ k) := by
  obtain ⟨i, hi, hri⟩ := h
  refine ⟨i ∘ₗ k, ?_, fun a c hac => ?_⟩
  · rw [← LinearMap.sub_comp, hi, LinearMap.add_comp, LinearMap.comp_assoc, ← hk]
    rfl
  · obtain ⟨b, h1, h2⟩ := exists_ne_zero_of_comp hac
    have h3 := ht (hr a b h1) (hri b c h2)
    rwa [zero_add, add_comm] at h3

include hm ht in
/-- A map with an inverse up to homotopy **is the identity up to a sign** if its square and its
third power are homotopic to multiples of one map. -/
theorem id_smul {F F' F'' J : Module.End ℤ (N.CriticalClass →₀ ℤ)} {e : ℝ} (he : 0 ≤ e)
    (hF : F ∘ₗ N.differential = N.differential ∘ₗ F)
    (hFr : ∀ a b, F (.single a 1) b ≠ 0 → r 0 e a b)
    (hJ : J ∘ₗ N.differential = N.differential ∘ₗ J)
    (hJr : ∀ a b, J (.single a 1) b ≠ 0 → r 0 e a b)
    (hJF : AreHomotopic {p | r 1 e p.1 p.2} (J ∘ₗ F) .id) {χ χ' χ'' : ℤˣ}
    (h : AreHomotopic {p | r 1 e p.1 p.2} F' (χ • F ∘ₗ F))
    (h' : AreHomotopic {p | r 1 e p.1 p.2} F'' (χ' • F' ∘ₗ F))
    (h'' : AreHomotopic {p | r 1 e p.1 p.2} F'' (χ'' • F ∘ₗ F)) :
    AreHomotopic {p | r 1 (4 * e) p.1 p.2} .id ((χ'' * χ' * χ) • F) := by
  have hm' {f g : Module.End ℤ (N.CriticalClass →₀ ℤ)} {c c' : ℝ} (hc : c ≤ c')
      (h : AreHomotopic {p | r 1 c p.1 p.2} f g) : AreHomotopic {p | r 1 c' p.1 p.2} f g :=
    mono' (r := r) hm hc h
  have hr {f g : Module.End ℤ (N.CriticalClass →₀ ℤ)} {c : ℝ} {χ : ℤˣ}
      (h : AreHomotopic {p | r 1 c p.1 p.2} f (χ • g)) :
      AreHomotopic {p | r 1 (c + e) p.1 p.2} (f ∘ₗ F) (χ • g ∘ₗ F) :=
    comp_right (r := r) ht h hF hFr
  have hl {f g : Module.End ℤ (N.CriticalClass →₀ ℤ)} {c : ℝ} {χ : ℤˣ}
      (h : AreHomotopic {p | r 1 c p.1 p.2} f (χ • g)) :
      AreHomotopic {p | r 1 (c + e) p.1 p.2} (J ∘ₗ f) (χ • J ∘ₗ g) := by
    have h1 := comp_left (r := r) ht h hJ hJr
    rwa [show J ∘ₗ (χ • g) = χ • J ∘ₗ g from LinearMap.comp_smul ..] at h1
  have h1 : AreHomotopic {p | r 1 (2 * e) p.1 p.2} (F ∘ₗ F)
      ((χ'' * χ' * χ) • F ∘ₗ F ∘ₗ F) := by
    have h1 : AreHomotopic {p | r 1 (2 * e) p.1 p.2} (χ'' • F ∘ₗ F) (χ' • χ • F ∘ₗ F ∘ₗ F) :=
      (hm' (by linarith) h''.symm).trans ((hm' (by linarith) h').trans
        ((hm' (by linarith) (hr h)).smul χ'))
    have h2 := h1.smul χ''
    rwa [smul_smul, Int.units_mul_self, one_smul, smul_smul, smul_smul] at h2
  have h2 : AreHomotopic {p | r 1 (2 * e) p.1 p.2} (J ∘ₗ F ∘ₗ F) F := by
    have h2 := hr (χ := 1) (f := J ∘ₗ F) (g := .id) (by rwa [one_smul])
    rw [one_smul] at h2
    exact hm' (by linarith) h2
  have h3 : AreHomotopic {p | r 1 (3 * e) p.1 p.2} (J ∘ₗ F ∘ₗ F ∘ₗ F) (F ∘ₗ F) := by
    have h3 := hr (χ := 1) (f := J ∘ₗ F ∘ₗ F) (g := F) (by rwa [one_smul])
    rw [one_smul] at h3
    exact hm' (by linarith) h3
  have h4 : AreHomotopic {p | r 1 (3 * e) p.1 p.2} F ((χ'' * χ' * χ) • F ∘ₗ F) :=
    (hm' (by linarith) h2.symm).trans ((hm' (by linarith) (hl h1)).trans (h3.smul _))
  exact (hm' (by linarith) hJF.symm).trans ((hm' (by linarith) (hl h4)).trans
    ((hm' (by linarith) h2).smul _))

end CountedDatum.AreHomotopic

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {P : DataPath Y T} {s t : T} {η ρ : ℝ}

variable (P) in
/-- The small forms on a moving cylinder. -/
private def smallForms (L : TimeLine s s) (ρ : ℝ) : Set (ℝ × Y → PairSpace) :=
  {ζ | (P.line L).IsForm ζ ∧ tsupport ζ ⊆ (P.toLine L).core ∧ ∀ x, ‖ζ x‖ ≤ ρ}

private theorem two_smul_mem {L : TimeLine s s} {ζ : ℝ × Y → PairSpace}
    (h : ζ ∈ P.smallForms L ρ) : (2 : ℝ) • ζ ∈ P.smallForms L (2 * ρ) :=
  ⟨h.1.const_smul 2, (closure_mono (Function.support_const_smul_subset 2 ζ)).trans h.2.1,
    fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_two]
      linarith [h.2.2 x]⟩

/-- Constant functions with the same bound. -/
private theorem eq_of_bound_eq {L L' : TimeLine s s} (h : ∀ τ, L.toFun τ = s)
    (h' : ∀ τ, L'.toFun τ = s) (hb : L.bound = L'.bound) : L = L' := by
  obtain ⟨f, _, b, _, _, _⟩ := L
  obtain ⟨f', _, b', _, _, _⟩ := L'
  obtain rfl : f = f' := funext fun τ => (h τ).trans (h' τ).symm
  obtain rfl : b = b' := hb
  rfl

/-- Constant functions are joined to a constant function. -/
private theorem joint_eq {r : ℝ} {L L' : TimeLine s s} (h : ∀ τ, L.toFun τ = s)
    (h' : ∀ τ, L'.toFun τ = s) (hr : 0 < r) (τ) : (L.joint L' hr).toFun τ = s := by
  show L.toFun _ + L'.toFun _ - s = s
  rw [h, h', add_sub_cancel_right]

variable [MeasurableSpace Y] [BorelSpace Y]
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}

variable (P) in
/-- `F` is the map of a moving cylinder between equal data, made regular by a small form. -/
private def IsLoopMap (L : TimeLine s s) (ρ : ℝ) {c : (P.datum s).Change} (hr : c.datum.IsRegular)
    (d) (F : Module.End ℤ ((hr.counted d).CriticalClass →₀ ℤ)) : Prop :=
  IsMapOf (N := hr.counted d) (N' := hr.counted d) ((P.toLine L).change c c).ends
    (((P.toLine L).change c c).equation 1) (P.smallForms L ρ) F

variable (P) in
/-- The complex sign of a moving cylinder between equal data. -/
private def IsLoopSign (L : TimeLine s s) {c : (P.datum s).Change} (hr : c.datum.IsRegular)
    (d : c.datum.OrientationData) (e : ℤˣ) : Prop :=
  IsComplexSign (N := hr.counted d) (N' := hr.counted d) ((P.toLine L).change c c).ends e

private theorem exists_isLoopMap (L : TimeLine s s) (hρ : 0 < ρ) {c : (P.datum s).Change}
    (hA : c.allowed = univ) (hr : c.datum.IsRegular) (d) : ∃ F, P.IsLoopMap L ρ hr d F := by
  have hB : ((P.toLine L).change c c).bundle.IsFormRange ((P.toLine L).change c c).core
      (P.smallForms L ρ) := SpincBundle.isFormRange_norm_le _ _ hρ
  obtain ⟨F, hF⟩ := SliceDatum.Line.exists_isMapOf (N := hr.counted d) (N' := hr.counted d)
    (C := univ) hB fun ζ _ => ⟨fun _ _ _ _ => hA.superset trivial, fun _ _ _ => trivial⟩
  refine ⟨F, hF.mono fun ζ hζ =>
    ⟨hB.two_smul.isForm hζ, hB.two_smul.tsupport_subset hζ, fun x => ?_⟩⟩
  have h1 := hζ.2.2 x
  rw [Pi.smul_apply, norm_smul, Real.norm_two] at h1
  linarith [norm_nonneg (ζ x)]

namespace IsWideControl

variable (hR : P.IsWideControl t R) (hη : 0 < η)
include hR hη

/-- The map of a joined line between equal data is the composite of the maps of the parts. -/
private theorem exists_areHomotopic_joint (m : ℕ) : ∃ ρ > 0, ∀ {s} {r : ℝ} {L L' M : TimeLine s s}
    (hr : 0 < r), L.joint L' hr = M → 21 ≤ r → 2 * M.bound ≤ m → L.IsSlow t ρ m → L'.IsSlow t ρ m →
      ∀ {c : (P.datum s).Change}, P.IsNearChange ρ c → c.allowed = univ →
        ∀ {h : c.datum.IsRegular} {d F F' G}, P.IsLoopMap L ρ h d F → P.IsLoopMap L' ρ h d F' →
          P.IsLoopMap M ρ h d G → ∀ {e e' e''}, P.IsLoopSign L h d e → P.IsLoopSign L' h d e' →
            P.IsLoopSign M h d e'' → CountedDatum.AreHomotopic (N := h.counted d)
              (N' := h.counted d) {p | R c.datum c.datum 1 η p.1 p.2} G
                ((e'' * (e * e')) • F' ∘ₗ F) := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hR.exists_keepsJoints hη m
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hR.exists_relation hη (m + m)
  refine ⟨min (ρ₁ / 2) (ρ₂ / 4), by positivity, ?_⟩
  rintro s r L L' _ hr rfl hr21 hm hL hL' c hc hA h d F F' G hF hF' hG e e' e'' he he' he''
  set ρ := min (ρ₁ / 2) (ρ₂ / 4)
  have e1 : 2 * ρ ≤ ρ₁ := by linarith [min_le_left (ρ₁ / 2) (ρ₂ / 4)]
  have e2 : 4 * ρ ≤ ρ₂ := by linarith [min_le_right (ρ₁ / 2) (ρ₂ / 4)]
  have hρ : 0 < ρ := by positivity
  have hm' : 2 * (L.bound + L'.bound + r + 23) ≤ m := hm
  let N := h.counted d
  let V := (P.toLine L).change c c
  let V' := (P.toLine L').change c c
  have hB : V.bundle.IsFormRange V.core (P.smallForms L (2 * ρ)) :=
    SpincBundle.isFormRange_norm_le _ _ (by positivity)
  have hB' : V'.bundle.IsFormRange V'.core (P.smallForms L' (2 * ρ)) :=
    SpincBundle.isFormRange_norm_le _ _ (by positivity)
  have hc' : IsTame c.datum.isLocalFrameOn c.datum.field fun _ => (P.form s, 0) := P.isTame s
  have hk (b : ℝ) := h₁ (by linarith [L'.one_le_bound]) (by linarith [L.one_le_bound])
    (hL.mono (by linarith)) (hL'.mono (by linarith)) (hc.mono (by linarith))
    (hc.mono (by linarith)) (hc.mono (by linarith)) h d h d h d hc' hB hB'
    (fun ζ hζ x => (hζ.2.2 x).trans e1) (fun ζ hζ x => (hζ.2.2 x).trans e1) (r := 21) (b := b)
    (by norm_num) fun J _ a _ u _ ζ _ => ⟨fun _ _ _ _ => hA.superset trivial, fun _ _ _ => trivial⟩
  -- the composite is the map of the joined line without a perturbation on the neck
  let J := (P.joint L L' hr).change c c c
  obtain ⟨g₁, hg₁⟩ := (hk 42).exists_isMapOf hB hB' J hr21 (a := 0) (s := 0) (by simp) (.inl rfl)
  have h6 := (hk 42).areHomotopic_comp_of_isComplexSign le_rfl hB hB' J hr21
    (fun _ => P.isSmooth_pairI) (fun _ => P.isSmooth_pairI) he he' he'' (F := F) (G := F')
    (hF.mono fun ζ => two_smul_mem) (hF'.mono fun ζ => two_smul_mem) hg₁
  obtain ⟨-, g₀, -, -, -, hg₀, h3⟩ :=
    (hk (2 * r + 5)).exists_areHomotopic_off J hr21 le_rfl hB hB' hg₁
  -- which is the given map
  let V₁ := (P.toLine (L.joint L' hr)).change c c
  obtain ⟨Q, hQ, hQe, -, hQt⟩ := SpincBundle.Ends.exists_equation_eq V₁.ends V₁.isForm_base
  have h4 : J.equation hc' 0 = Q.equation () := (P.equation_joint L L' hr c c c hc').trans hQt.symm
  have hG' : IsMapOf (N := N) (N' := N) V₁.ends (Q.equation ())
      (P.smallForms (L.joint L' hr) (2 * ρ)) G :=
    (show Q.equation () = V₁.equation 1 from hQt) ▸
      hG.mono fun ζ hζ => ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans (by linarith)⟩
  have hg₀' : IsMapOf (N := N) (N' := N) V₁.ends (Q.equation ())
      (J.forms (P.smallForms L (2 * ρ)) (P.smallForms L' (2 * ρ))) g₀ := h4 ▸ hg₀
  have h5 : CountedDatum.AreHomotopic {p | R N.toSliceDatum N.toSliceDatum 1 η p.1 p.2} G g₀ := by
    refine IsMapOf.areHomotopic (K := V₁.core) (l := ()) (l' := ()) (by simp) V₁.isCompact_core
      (fun U => V₁.nonempty_inter_interior_core) (fun U => V₁.exists_time_pos)
      (SpincBundle.isFormRange_norm_le _ _ (by positivity)) hQ.hasNecks (fun m => ?_)
      (fun z hz ζ hζ => ?_) hG' (hg₀'.mono fun ζ hζ =>
        ⟨hζ.1, ((J.isFormRange_forms hB hB').tsupport_subset hζ).trans J.cores_subset,
          J.norm_le_of_mem_forms (fun ζ hζ => hζ.2.2) (fun ζ hζ => hζ.2.2) hζ⟩)
    · obtain ⟨k, hk⟩ := hQe m
      exact hk ▸ V₁.disjoint_core_endTerm k
    · rw [hQt]
      have h6 := two_smul_mem hζ
      exact ⟨fun _ _ _ _ => hA.superset trivial, fun hv hs hd => h₂ (L := L.joint L' hr)
        (hm.trans (by push_cast; linarith [m.cast_nonneg (α := ℝ)]))
        ((hL.joint hr hL').mono (by linarith)) (hc.mono (by linarith)) (hc.mono (by linarith)) h d h
        d h6.1 h6.2.1 (fun x => (h6.2.2 x).trans (by linarith)) (by norm_num) hv hs hd⟩
  exact h5.trans (h3.symm.trans h6)

/-- **The map of a resting line** is the identity up to a homotopy and its complex sign if all pairs
are allowed. -/
theorem exists_areHomotopic_of_allowed (m : ℕ) : ∃ ρ > 0, ∀ {s} {L : TimeLine s s}
    (_ : ∀ τ, L.toFun τ = s), ‖s - t‖ ≤ ρ → 2 * L.bound ≤ m → ∀ {c : (P.datum s).Change},
      P.IsNearChange ρ c → c.allowed = univ → ∀ {hr : c.datum.IsRegular} {d}
        {X : (hr.counted d).Enlargement}, let V := (P.toLine L).change c (c.enlarge X)
        ∀ {B}, V.bundle.IsFormRange V.core B → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) → ∀ {g},
          IsMapOf (N := hr.counted d) (N' := X.datum) V.ends (V.equation 1) B g →
            ∀ {χ}, IsComplexSign (N := hr.counted d) (N' := X.datum) V.ends χ →
              CountedDatum.AreHomotopic {p | R (hr.counted d).toSliceDatum X.datum.toSliceDatum 1 η
                p.1 p.2} X.map (χ • g) := by
  have h0 : 0 < η / 4 := by positivity
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hR.exists_areHomotopic_joint h0 (3 * m + 176)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hR.exists_inverse h0 m
  obtain ⟨ρ₃, hρ₃, h₃⟩ := hR.exists_relation_of_isMapOf h0 m
  refine ⟨min ρ₁ (min ρ₂ (ρ₃ / 2)), by positivity, ?_⟩
  intro s L hL hs hm c hc hA hr d X V B hB hBρ g hg χ hχ
  obtain ⟨q, hq, A, hq'⟩ := c
  obtain rfl : A = univ := hA
  obtain ⟨A, hA, hA', hX⟩ := X
  obtain rfl : A = univ := univ_subset_iff.1 hA'
  set ρ := min ρ₁ (min ρ₂ (ρ₃ / 2))
  have e1 : ρ ≤ ρ₁ := min_le_left _ _
  have e2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : 2 * ρ ≤ ρ₃ := by linarith [(min_le_right ρ₁ _).trans (min_le_right ρ₂ (ρ₃ / 2))]
  have hρ : 0 < ρ := by positivity
  let c : (P.datum s).Change := ⟨q, hq, univ, hq'⟩
  let N := hr.counted d
  let F : Module.End ℤ (N.CriticalClass →₀ ℤ) := g
  have hF (ρ' : ℝ) (h : ρ ≤ ρ') : P.IsLoopMap L ρ' hr d F := hg.mono fun ζ hζ =>
    ⟨hB.isForm hζ, hB.tsupport_subset hζ, fun x => (hBρ ζ hζ x).trans h⟩
  have hsl {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s) {ρ' : ℝ} (h : ρ ≤ ρ') (k : ℕ) :
      L.IsSlow t ρ' k := (L.isSlow_of_eq hL (hs.trans h)).of_le (Nat.zero_le _)
  -- the longer lines
  have h21 : (0 : ℝ) < 21 := by norm_num
  have hb := L.one_le_bound
  let M₁ := L.joint L h21
  let M₂ := L.joint M₁ h21
  have hM₁ := joint_eq hL hL h21
  have hM₂ : L.joint L (r := L.bound + 65) (by linarith) = M₂ :=
    eq_of_bound_eq (joint_eq hL hL _) (joint_eq hL hM₁ h21) (show L.bound + L.bound +
      (L.bound + 65) + 23 = L.bound + (L.bound + L.bound + 21 + 23) + 21 + 23 by ring)
  have hb₁ : 2 * (L.bound + L.bound + 21 + 23) ≤ (3 * m + 176 : ℕ) := by
    push_cast
    linarith
  have hb₂ : 2 * (L.bound + (L.bound + L.bound + 21 + 23) + 21 + 23) ≤ (3 * m + 176 : ℕ) := by
    push_cast
    linarith
  obtain ⟨F₁, hF₁⟩ := exists_isLoopMap (P := P) M₁ hρ₁ (c := c) rfl hr d
  obtain ⟨F₂, hF₂⟩ := exists_isLoopMap (P := P) M₂ hρ₁ (c := c) rfl hr d
  have hχ₀ : P.IsLoopSign L hr d χ := hχ
  obtain ⟨e₁, he₁⟩ : ∃ e, P.IsLoopSign M₁ (c := c) hr d e := P.exists_isComplexSign
  obtain ⟨e₂, he₂⟩ : ∃ e, P.IsLoopSign M₂ (c := c) hr d e := P.exists_isComplexSign
  have k₁ := h₁ (M := M₁) h21 rfl le_rfl hb₁ (hsl hL e1 _) (hsl hL e1 _) (hc.mono e1) rfl
    (hF ρ₁ e1) (hF ρ₁ e1) hF₁ hχ₀ hχ₀ he₁
  have k₂ := h₁ (M := M₂) h21 rfl le_rfl hb₂ (hsl hL e1 _) (hsl hM₁ e1 _) (hc.mono e1) rfl
    (hF ρ₁ e1) hF₁ hF₂ hχ₀ he₁ he₂
  have k₃ := h₁ (M := M₂) _ hM₂ (by linarith) hb₂ (hsl hL e1 _) (hsl hL e1 _) (hc.mono e1)
    rfl (hF ρ₁ e1) (hF ρ₁ e1) hF₂ hχ₀ hχ₀ he₂
  -- the inverse
  obtain ⟨J, hJ, hJr, hJF⟩ := h₂ hL (hs.trans e2) hm (c := c) (hc.mono e2) rfl (hr := hr) (d := d)
    hB (fun ζ hζ x => (hBρ ζ hζ x).trans e2) (F := F) hg
  have hFr (a b) (hab : F (.single a 1) b ≠ 0) : R N.toSliceDatum N.toSliceDatum 0 (η / 4) a b :=
    h₃ hm (hsl hL (by linarith) _) (c := c) (c' := c) (hc.mono (by linarith))
      (hc.mono (by linarith)) (hr := hr) (d := d) (hr' := hr) (d' := d)
      (SpincBundle.isFormRange_norm_le _ _ (by positivity)) (fun ζ hζ x => (hζ.2.2 x).trans e3)
      ((hF ρ le_rfl).mono fun ζ => two_smul_mem) hab
  have h4 := CountedDatum.AreHomotopic.id_smul (N := N)
    (r := fun j e a b => R N.toSliceDatum N.toSliceDatum j e a b) (fun h h' => hR.mono h h')
    (fun h h' => hR.trans (c := c) (c' := c) (c'' := c) h h') h0.le
    (LinearMap.ext (hg.map_differential (by simp))) hFr hJ hJr hJF k₁ k₂ k₃
  have h5 : e₂ * (χ * χ) * (e₂ * (χ * e₁)) * (e₁ * (χ * χ)) = χ := by
    have h6 := Int.units_mul_self χ
    have h7 := Int.units_mul_self e₁
    have h8 := Int.units_mul_self e₂
    calc _ = e₂ * e₂ * (e₁ * e₁) * (χ * χ) * (χ * χ) * χ := by ac_rfl
      _ = χ := by rw [h6, h7, h8, one_mul, one_mul, one_mul, one_mul]
  rw [show 4 * (η / 4) = η by ring, h5] at h4
  have hX : CountedDatum.Enlargement.map (N := N) ⟨univ, hA, hA', hX⟩ = LinearMap.id :=
    Finsupp.lmapDomain_id ℤ ℤ
  exact hX ▸ h4

end IsWideControl

end DataPath

end FurtherProofs.MonopoleKnot
