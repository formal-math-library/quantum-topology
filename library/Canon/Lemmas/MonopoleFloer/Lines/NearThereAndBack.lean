/-
There and back between near times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LinePaths
import Canon.Lemmas.MonopoleFloer.Lines.ComplexPairs
import Canon.Lemmas.MonopoleFloer.Lines.Composite
import Canon.Lemmas.MonopoleFloer.Lines.ConstantHomotopy
import Canon.Lemmas.MonopoleFloer.Lines.ControlledLimits
import Canon.Lemmas.MonopoleFloer.Lines.JointPath
import Canon.Lemmas.MonopoleFloer.Lines.MovingEquations
import Canon.Lemmas.MonopoleFloer.Lines.RestingLines
import Canon.Lemmas.MonopoleFloer.Lines.RestingMaps
import Canon.Lemmas.MonopoleFloer.Lines.ToItself
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.StartPath

/-!
# There and back at near times

Moving cylinders lead from one time of a path of data to a near one and back.  The joined cylinder
is deformed to one which does not move.  So the composite of the continuation maps is the inclusion
of the chains, up to a sign and a homotopy, whose entries are controlled.  This holds for data with
flat connections, for all perturbations near the one-forms of the path and for all allowed pairs
which the equations keep, and for data without flat connections if all pairs are allowed.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_areHomotopic_of_path`: deformed joined cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_areHomotopic_comp`
-/

open Filter MonopoleFloer Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsComplexSign IsMapOf Keeps limits)

/-- The equations of lines which are isomorphic up to the metric and a form. -/
theorem SliceDatum.Line.relates_equation {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {N N' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V V' : N.Line N'.toSliceDatum f f'}
    {F : V.bundle.Transport V'.bundle} {θ} (h : F.IsFlat V.ends V'.ends θ)
    {ζ : ℝ × Y → PairSpace}
    (hζ : ∀ x, F.value x (V'.base (F.map x) + ζ (F.map x)) = V.base x) :
    F.Relates (V.equation 1) ((V'.equation F.metric).add fun _ => ζ) where
  metric_eq_one := rfl
  metric_eq := rfl
  term_eq {u} x hu := by
    refine (congrArg₂ (· + ·) (h.relates_equation.term_eq x hu) (hζ x).symm).trans
      ((map_add _ _ _).symm.trans (congrArg (F.value x) ?_))
    exact (add_assoc _ _ _).symm

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {P : DataPath Y T} {t : T}
  {η : ℝ}

/-- The constant function. -/
private def rest (s : T) {b : ℝ} (hb : 1 ≤ b) : TimeLine s s where
  toFun _ := s
  contDiff := contDiff_const
  bound := b
  one_le_bound := hb
  eq_left _ _ := rfl
  eq_right _ _ := rfl

private theorem isSlow_rest {s s' : T} {ρ : ℝ} {m : ℕ} {L : TimeLine s s'} (h : L.IsSlow t ρ m)
    {b : ℝ} (hb : 1 ≤ b) : (rest s hb).IsSlow t ρ 0 := by
  have h1 : ‖s - t‖ ≤ ρ := by
    simpa [L.eq_left (-L.bound - 1) (by linarith)] using h.norm_sub_le (-L.bound - 1)
  exact ⟨fun _ => h1, fun _ => by simpa [rest] using (norm_nonneg _).trans h1, fun i => i.elim0,
    fun _ _ _ _ _ => rfl⟩

private theorem pos_radius : (0 : ℝ) < 21 := by norm_num

/-- **The map of a joined cylinder** is the one of another cylinder, if a path of metrics and forms
leads there. -/
theorem exists_areHomotopic_of_path {s s' s'' : T} {L : TimeLine s s'} {L' : TimeLine s' s''}
    {K : TimeLine s s''} {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {c'' : (P.datum s'').Change} {pos_radius : (0 : ℝ) < 21}
    {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {hr'' : c''.datum.IsRegular} {d''}
    {C : Set ((hr.counted d).CriticalClass × (hr''.counted d'').CriticalClass)}
    {hc : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)}
    {B B' B₀ : Set (ℝ × Y → PairSpace)}
    (hJ : SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
      (N'' := hr''.counted d'') ((P.toLine L).change c c') ((P.toLine L').change c' c'') C hc B B'
      21 47)
    (hB : (P.line L).IsFormRange (P.toLine L).core B)
    (hB' : (P.line L').IsFormRange (P.toLine L').core B')
    {E : (P.toLine (L.joint L' pos_radius)).bundle.Transport (P.toLine K).bundle} {θ}
    (hEx : ∀ x, E.map x = x)
    (hEθ : E.IsFlat (P.toLine (L.joint L' pos_radius)).cylinders (P.toLine K).cylinders θ) {χ : ℤˣ}
    (hχ : E.HasSign (N := hr.counted d) (N' := hr''.counted d'')
      ((P.toLine (L.joint L' pos_radius)).change c c'').ends ((P.toLine K).change c c'').ends χ)
    {Q : (P.toLine K).bundle.Family ℝ} (hQ : ∀ l x, ((Q.metric l).toFun x).PosDef)
    (hQ1 : ∀ l, ∀ x ∉ (P.toLine K).core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0)
    (hE : Q.metric 0 = E.metric) (hEb : ∀ x, E.value x ((P.toLine K).base x + Q.form 0 x) =
      (P.toLine (L.joint L' pos_radius)).base x) (h1 : Q.metric 1 = 1 ∧ Q.form 1 = 0)
    (hB₀ : (P.line K).IsFormRange (P.toLine K).core B₀)
    (hk : ∀ l ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ B₀, Keeps (N := hr.counted d) (N' := hr''.counted d'')
      ((P.toLine K).change c c'').ends C ((((P.toLine K).change c c'').equation (Q.metric l)).add
        fun _ => Q.form l + (2 : ℝ) • ζ)) {g}
    (hg : IsMapOf (N := hr.counted d) (N' := hr''.counted d'')
      ((P.joint L L' pos_radius).change c c' c'').line.ends
      (((P.joint L L' pos_radius).change c c' c'').equation hc
        (((P.joint L L' pos_radius).change c c' c'').weight 0 0))
      (((P.joint L L' pos_radius).change c c' c'').forms B B') g) :
    ∃ m, IsMapOf (N := hr.counted d) (N' := hr''.counted d'')
      ((P.toLine K).change c c'').ends (((P.toLine K).change c c'').equation 1) B₀ m ∧
        CountedDatum.AreHomotopic C g (χ • m) := by
  let J := (P.joint L L' pos_radius).change c c' c''
  obtain ⟨θ', hθ'⟩ := SliceDatum.Line.exists_isFlat_change (V := P.toLine (L.joint L' pos_radius))
    (V' := P.toLine K) hEθ c c''
  have h2 : E.Relates (J.equation hc 0)
      ((((P.toLine K).change c c'').equation (Q.metric 0)).add fun _ => Q.form 0) := by
    rw [hE, P.equation_joint]
    exact SliceDatum.Line.relates_equation (N := hr.counted d) (N' := hr''.counted d'')
      (V := (P.toLine (L.joint L' pos_radius)).change c c'') (V' := (P.toLine K).change c c'') hθ'
      fun x => (congrArg (fun y => E.value x ((P.toLine K).base y + Q.form 0 y)) (hEx x)).trans
        (hEb x)
  have hJ' : SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
      (N'' := hr''.counted d'') ((P.toLine L).change c c') ((P.toLine L').change c' c'') C hc B B'
      21 (2 * J.radius + 5) := by
    have h3 : 2 * J.radius + 5 = 47 := by
      show (2 * 21 + 5 : ℝ) = 47
      norm_num
    exact h3 ▸ hJ
  exact SliceDatum.Line.KeepsJoints.exists_areHomotopic_of_family
    (N := hr.counted d) (N' := hr'.counted d') (N'' := hr''.counted d'')
    (V := (P.toLine L).change c c') (V' := (P.toLine L').change c' c'') (C := C) (hc := hc) J
    (show (21 : ℝ) ≤ 21 from le_rfl) hJ' hB hB' (F := E) (V₀ := (P.toLine K).change c c'')
    (SliceDatum.Line.image_subset_core (V := P.toLine (L.joint L' pos_radius))
      (V₀ := P.toLine K) hEθ) hθ' hχ (Q := Q) hQ hQ1 h2 h1 hB₀ hk hg

namespace IsWideControl

variable {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}

/-- The limits of monopoles on constant cylinders, whose perturbation has a weight. -/
private theorem exists_relation_cylinder (hR : P.IsWideControl t R) (hη : 0 < η) (m : ℕ) : ∃ ρ > 0,
    ∀ {s} {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s), ‖s - t‖ ≤ ρ → 2 * L.bound ≤ m →
      ∀ {c : (P.datum s).Change}, P.IsNearChange ρ c → ∀ {hr : c.datum.IsRegular} {d}
        {X : (hr.counted d).Enlargement}
        (hc : IsTame c.datum.isLocalFrameOn c.datum.field fun _ => (P.form s, 0)) {γ : ℝ → ℝ}
        {b : ℝ}, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ Icc 0 1) → (∀ t, b < |t| → γ t = 1) → 2 * b ≤ m →
        let V := (P.toLine L).change c (c.enlarge X)
        let h := P.isCylinder_toLine hL c
        ∀ {ζ : ℝ × Y → PairSpace}, V.bundle.IsForm ζ → tsupport ζ ⊆ V.core → (∀ x, ‖ζ x‖ ≤ ρ) →
          ∀ {Q : V.bundle.Family Unit}, Q.IsCylindrical V.ends → Q.metric () = 1 →
            (h.neck ()).HasGrowth (fun v x => Q.term () v x -
              ((h.equation (D := c.datum) hc γ).add fun _ => ζ).term v x)
                (Icc (-L.bound) L.bound) ρ →
            ∀ {v x y}, v ∈ withLimits (SpincBundle.Ends.toEnd V.ends)
              (limits (N := hr.counted d) (N' := X.datum) x y) →
            (Q.problem fun _ _ => ()).IsSolution ((), v) →
            (Q.problem fun _ _ => ()).HasDimension ((), v) (-1) →
              R (hr.counted d).toSliceDatum X.datum.toSliceDatum 1 η x y := by
  borelize Y
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hR.of_solution (m + m + m) hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_isNearTerm_add_of_subset (Λ := Unit) t m
    (show 0 < ρ₁ / 3 by positivity)
  refine ⟨min (ρ₁ / 3) ρ₂, by positivity, ?_⟩
  intro s L hL hs' hm c hc' hr d X hc γ b hγ hγ1 hγb hb V h ζ hζ hζ' hζρ Q hQ hQ1 hQr v x y hv hs hd
  let W : V.bundle.Continuation (hr.counted d) (hr.counted d) := ((P.toLine L).change c c).ends
  have hj : SpincBundle.Cobordism.IsCylinder W fun _ => OpenPartialHomeomorph.refl (ℝ × Y) := h
  have hf {ζ : ℝ × Y → PairSpace} (hζ : V.bundle.IsForm ζ) : ∃ C : V.bundle.Family Unit,
      C.equation () = (hj.equation (D := c.datum) hc γ).add fun _ => ζ := by
    obtain ⟨C, -, -, h1, -⟩ := hj.exists_start (D := c.datum) hc hγ hγb hζ
    exact ⟨C.comp (f := fun _ : Unit => ((), 1)) contDiff_const, h1 1 (by norm_num)⟩
  obtain ⟨C, hC⟩ := hf hζ
  obtain ⟨C₀, hC₀⟩ := hf (SpincBundle.isForm_zero (S := V.bundle))
  have h3 : C₀.term () = (h.equation (D := c.datum) hc γ).term :=
    (congrArg Equation.term hC₀).trans (funext fun _ => add_zero _)
  have h4 : P.IsNearTerm L c.perturbation c.perturbation (ρ₁ / 3) m (C₀.term ()) :=
    h3 ▸ isNearTerm_cylinder hL (hc'.mono (min_le_left _ _)) hc h hγ hγ1 hγb hb
  have h0 : 0 < m := by exact_mod_cast (by linarith [L.one_le_bound] : (0 : ℝ) < m)
  have hm' : L.bound - -L.bound ≤ m := by linarith
  have h5 : P.IsNearTerm L c.perturbation c.perturbation (ρ₁ / 3 + ρ₁ / 3) (m + m) (C.term ()) := by
    have h6 := h₂ (L := L) (fun τ => by rw [hL]; exact hs'.trans (min_le_right _ _)) h4 hζ
      (hζ'.trans (prod_mono_left (Icc_subset_iUnion hm' h0)))
        fun x => (hζρ x).trans (min_le_right _ _)
    refine (congrArg (P.IsNearTerm L c.perturbation c.perturbation _ (m + m)) ?_).mpr h6
    exact (congrArg Equation.term hC).trans (funext₂ fun v x =>
      congrArg (· + ζ x) (congrFun (congrFun h3 v) x).symm)
  obtain ⟨r, hr2, hr0, hr1⟩ := hQr
  have h6 : P.IsNearTerm L c.perturbation c.perturbation (ρ₁ / 3 + ρ₁ / 3 + ρ₁ / 3) (m + m + m)
      (Q.term ()) := by
    refine h5.add (r := r) (a := fun i : Fin m => -L.bound + i) (fun τ x hx => ⟨(hr1 τ x hx).1, ?_⟩)
      (fun τ hτ => funext (hr0 τ fun h7 => ?_)) fun v hv => funext fun x => ?_
    · rw [hL]
      refine (congrArg (fieldNorm (P.frame s) 0) (add_sub_cancel_left _ _)).trans_le
        ((hr1 τ x hx).2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (Icc_subset_iUnion hm' h0 h7)
      exact (hτ i).elim hi.2.not_gt hi.1.not_gt
    · have h7 := pathEquiv_datum (P := P.comp L.contDiff) (Q := P) rfl s 0
      have h8 : (h.neck ()).slice v = (P.comp L.contDiff).slice v :=
        congrArg (fun e : _ ≃ (ℝ × Y → PairSpace) => (e.symm v).2) h7
      have h9 := (hr2 v hv.1 x.1 x.2).symm
      rw [h8] at h9
      have h10 : C.term () v x = (h.equation (D := c.datum) hc γ).term v x + ζ x :=
        congrFun (congrFun (congrArg Equation.term hC) v) x
      have h11 : ((P.comp L.contDiff).datum 0).pathEquiv
          (0, fun τ => r τ ((P.comp L.contDiff).slice v τ)) x =
            Q.term () v x - ((h.equation (D := c.datum) hc γ).term v x + ζ x) :=
        (congrArg (fun e : _ ≃ (ℝ × Y → PairSpace) =>
          e (0, fun τ => r τ ((P.comp L.contDiff).slice v τ)) x) h7).symm.trans h9
      exact ((congrArg₂ (· + ·) h10 h11).trans (add_sub_cancel _ _)).symm
  have hL' : deriv L.toFun = 0 := by
    rw [show L.toFun = fun _ => s from funext hL]
    exact deriv_const' s
  rw [show ρ₁ / 3 + ρ₁ / 3 + ρ₁ / 3 = ρ₁ by ring] at h6
  refine h₁ L (fun τ => ⟨?_, ?_⟩) (c := c) (c' := c.enlarge X) hr d X.isRegular d (Q := Q) hQ1 hQ h6
    (j := 1) (by norm_num) hv hs hd
  · rw [hL]
    exact hs'.trans ((min_le_left _ _).trans (by linarith))
  · rw [hL']
    simpa using hρ₁.le

/-- **The map of a moving cylinder which does not move** is the inclusion of the chains, for a flat
determinant line and the complex orientation. -/
theorem exists_areHomotopic_map (hR : P.IsWideControl t R) (hη : 0 < η) (m : ℕ) : ∃ ρ > 0,
    ∀ {s} {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s), ‖s - t‖ ≤ ρ → 2 * L.bound + 44 ≤ m →
      ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, β t ∈ Icc 0 1) ∧ (∀ t, L.bound + 22 < |t| → β t = 1) ∧
        ∀ {c : (P.datum s).Change}, P.IsNearChange ρ c →
          HasFlatConnection c.datum.isLocalFrameOn c.datum.field → ∀ {hr : c.datum.IsRegular} {d}
            {X : (hr.counted d).Enlargement}
            {hc : IsTame c.datum.isLocalFrameOn c.datum.field fun _ => (P.form s, 0)},
            let V := (P.toLine L).change c (c.enlarge X)
            ∀ {B}, V.bundle.IsFormRange V.core B → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) →
              (∀ l ∈ Icc (0 : ℝ) 1, Keeps (N := hr.counted d) (N' := X.datum) V.ends univ
                ((P.isCylinder_toLine hL c).equation (D := c.datum) hc fun t => 1 - l + l * β t)) →
              (∀ ζ ∈ B, Keeps (N := hr.counted d) (N' := X.datum) V.ends univ
                ((V.equation 1).add fun _ => (2 : ℝ) • ζ)) →
              ∀ {g}, IsMapOf (N := hr.counted d) (N' := X.datum) V.ends (V.equation 1) B g →
                ∀ {χ}, IsComplexSign (N := hr.counted d) (N' := X.datum) V.ends χ →
                  CountedDatum.AreHomotopic {p | R (hr.counted d).toSliceDatum
                    X.datum.toSliceDatum 1 η p.1 p.2} X.map (χ • g) := by
  obtain ⟨ρ, hρ, h⟩ := exists_relation_cylinder hR hη m
  refine ⟨ρ / 2, by positivity, fun {s L} hL hs hm => ?_⟩
  obtain ⟨β, hβ, hβ1, hβr, -, hβe⟩ := P.exists_equation_toLine hL (P.isTame s)
  refine ⟨β, hβ, hβ1, hβr, ?_⟩
  intro c hc' hf hr d X hc V B hB hBρ hk hk1 g hg χ hχ
  let N := hr.counted d
  let W : V.bundle.Continuation N N := ((P.toLine L).change c c).ends
  have hW : W.enlarge X = V.ends := (P.toLine L).ends_change _ _
  have hQ : V.equation 1 = (P.isCylinder_toLine hL c).equation (D := c.datum) hc β :=
    hβe c (c.enlarge X) rfl
  have hb0 := L.one_le_bound
  have h1 (ζ) (hζ : ζ ∈ B) (x : ℝ × Y) : ‖((2 : ℝ) • ζ) x‖ ≤ ρ := by
    refine (norm_smul (2 : ℝ) (ζ x)).trans_le
      ((mul_le_mul_of_nonneg_left (hBρ ζ hζ x) (norm_nonneg _)).trans_eq ?_)
    rw [Real.norm_ofNat]
    ring
  have hj : SpincBundle.Cobordism.IsCylinder W fun _ => OpenPartialHomeomorph.refl (ℝ × Y) :=
    P.isCylinder_toLine hL c
  refine hj.areHomotopic hc (by simp) hf (X := X) hβ hβ1 hβr hB (hW ▸ hk) (hW ▸ hQ ▸ hk1)
    (a := -L.bound) (b := L.bound) (by linarith) ?_ (hW ▸ hQ ▸ hg)
    (hj.map_eq (fun _ => P.isSmooth_pairI (L := L)) (hW ▸ hχ))
  rw [hW]
  refine ⟨ρ, hρ, fun {Q γ ζ} hQ hQ1 hγ hγ1 hγr hζ hQr {v x y} hv hs' hd => ?_⟩
  exact h hL (hs.trans (by linarith)) (by linarith) (hc'.mono (by linarith)) hc hγ hγ1 hγr
    (by linarith) ((hB.isForm hζ).const_smul 2)
    ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans (hB.tsupport_subset hζ))
    (h1 ζ hζ) hQ hQ1 hQr hv hs' hd

/-- **There and back** at near times.  The constant cylinder, the path `Q` of equations to it, which
are those of slowly moving cylinders, and the weight `β` do not depend on the perturbations and the
allowed pairs. -/
theorem exists_areHomotopic_comp (hR : P.IsWideControl t R) (hη : 0 < η) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∀ {s s'} {L : TimeLine s s'} {L' : TimeLine s' s}, L.bound = 1 →
      L'.bound = 1 → L.IsSlow t ρ 1 → L'.IsSlow t ρ 1 → ∃ (K : TimeLine s s)
        (hK : ∀ τ, K.toFun τ = s) (Q : (P.toLine K).bundle.Family ℝ) (β : ℝ → ℝ), K.bound = 46 ∧
        (∀ l, ∀ x ∉ (P.toLine K).core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0) ∧
        (∀ l ∈ Icc (0 : ℝ) 1, ∃ k : TimeLine s s, k.bound = K.bound ∧ k.IsSlow t ρ 4 ∧
          ∃ (F : (P.toLine k).bundle.Transport (P.toLine K).bundle) (θ : _),
            F.metric = Q.metric l ∧ (∀ x, F.map x = x) ∧
            F.IsFlat (P.toLine k).cylinders (P.toLine K).cylinders θ ∧
            ∀ x, F.value x ((P.toLine K).base x + Q.form l x) = (P.toLine k).base x) ∧
        ContDiff ℝ ∞ β ∧ (∀ t, β t ∈ Icc 0 1) ∧ (∀ t, 68 < |t| → β t = 1) ∧
        ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
          P.IsNearChange ρ c' →
          HasFlatConnection c.datum.isLocalFrameOn c.datum.field ∨ c.allowed = univ →
          ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
            {X : (hr.counted d).Enlargement}
            {hc : IsTame c.datum.isLocalFrameOn c.datum.field fun _ => (P.form s, 0)}
            {hc' : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)},
            let V := (P.toLine L).change c c'
            let V' := (P.toLine L').change c' (c.enlarge X)
            let V₀ := (P.toLine K).change c (c.enlarge X)
            ∀ {B B' B₀}, V.bundle.IsFormRange V.core B → V'.bundle.IsFormRange V'.core B' →
              V₀.bundle.IsFormRange V₀.core B₀ → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) →
              (∀ ζ ∈ B', ∀ x, ‖ζ x‖ ≤ ρ) → (∀ ζ ∈ B₀, ∀ x, ‖ζ x‖ ≤ ρ) →
              SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
                (N'' := X.datum) V V' univ hc' B B' 21 47 →
              (∀ l ∈ Icc (0 : ℝ) 1,
                (∀ ζ ∈ B₀, Keeps (N := hr.counted d) (N' := X.datum) V₀.ends univ
                  ((V₀.equation (Q.metric l)).add fun _ => Q.form l + (2 : ℝ) • ζ)) ∧
                Keeps (N := hr.counted d) (N' := X.datum) V₀.ends univ
                  ((P.isCylinder_toLine hK c).equation (D := c.datum) hc
                    fun t => 1 - l + l * β t)) →
              ∀ {F G}, IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
                {ζ | (2 : ℝ) • ζ ∈ B} F → IsMapOf (N := hr'.counted d') (N' := X.datum) V'.ends
                  (V'.equation 1) {ζ | (2 : ℝ) • ζ ∈ B'} G → ∃ χ : ℤˣ,
                    CountedDatum.AreHomotopic {p | R (hr.counted d).toSliceDatum
                      X.datum.toSliceDatum 1 η p.1 p.2} X.map (χ • G ∘ₗ F) := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hR.exists_keepsJoints hη 2
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hR.exists_keeps_of_transport hη 92
  obtain ⟨ρ₃, hρ₃, h₃⟩ := exists_areHomotopic_map hR hη 136
  obtain ⟨ρ₄, hρ₄, h₄⟩ := P.exists_path t
  obtain ⟨ρ₅, hρ₅, h₅⟩ := hR.exists_areHomotopic_of_allowed hη 92
  obtain ⟨ρ, hρ, h00, h01, h02, h03, h04, h05⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ ρ₁ ∧ 2 * ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧
      ρ ≤ ρ₄ ∧ ρ ≤ ρ₅ := by
    have h (x : ℝ) (hx : 0 < x) : ∀ᶠ ρ in 𝓝[>] 0, ρ ≤ x :=
      (eventually_le_nhds hx).filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, hρ, h⟩ := (eventually_mem_nhdsWithin.and ((h ρ₀ hρ₀).and ((h ρ₁ hρ₁).and
      ((h (ρ₂ / 2) (half_pos hρ₂)).and ((h ρ₃ hρ₃).and ((h ρ₄ hρ₄).and (h ρ₅ hρ₅))))))).exists
    exact ⟨ρ, hρ, h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩
  refine ⟨ρ, hρ, h00, fun {s s' L L'} hL1 hL1' hL hL' => ?_⟩
  -- the joined cylinder and the constant one
  let M := L.joint L' pos_radius
  let K : TimeLine s s := rest s M.one_le_bound
  have hK : ∀ τ, K.toFun τ = s := fun _ => rfl
  have hb : M.bound = 46 := by
    show L.bound + L'.bound + 21 + 23 = 46
    rw [hL1, hL1']
    norm_num
  have hKb : K.bound = 46 := hb
  have hM : M.IsSlow t ρ 2 := hL.joint pos_radius hL'
  have hK₀ : K.IsSlow t ρ 0 := isSlow_rest hL M.one_le_bound
  have hs : ‖s - t‖ ≤ ρ := hK₀.norm_sub_le 0
  obtain ⟨k, Q, hk0, hQ, hQ1, hQ1', hQc, hQk⟩ := h₄ (L := M) (L' := K) rfl hM
    (hK₀.of_le (Nat.zero_le _)) h04
  obtain ⟨β, hβ, hβ1, hβr, hβm⟩ := h₃ hK (hs.trans h03) (by rw [hKb]; norm_num)
  refine ⟨K, hK, Q, β, hKb, hQc, fun l hl => ?_, hβ, hβ1,
    fun t ht => hβr t (by rw [hKb]; linarith), ?_⟩
  · obtain ⟨hkb, hks, F, θ, hF, -, hF'⟩ := hQk l hl
    exact ⟨k l, hkb, hks, F, θ, hF, hF'⟩
  intro c c' hc hc' hf hr d hr' d' X ht ht' V V' V₀ B B' B₀ hB hB' hB₀ hBρ hBρ' hBρ₀ hJ hk F G hF hG
  obtain ⟨E, θ, hE, -, hEx, hEθ, hEb⟩ : ∃ (E : (P.toLine M).bundle.Transport (P.toLine K).bundle)
      (θ : _), E.metric = Q.metric 0 ∧ E.rotation.IsSlight ∧ (∀ x, E.map x = x) ∧
        E.IsFlat (P.toLine M).cylinders (P.toLine K).cylinders θ ∧
        ∀ x, E.value x ((P.toLine K).base x + Q.form 0 x) = (P.toLine M).base x :=
    hk0 ▸ (hQk 0 ⟨le_rfl, zero_le_one⟩).2.2
  have hX : (c.enlarge X).datum.IsRegular := X.isRegular
  -- the limits of monopoles of dimension minus one are related
  have hJC := h₁ (by norm_num [hL1]) (by norm_num [hL1']) ((hL.mono h01).of_le (by norm_num))
    ((hL'.mono h01).of_le (by norm_num)) (hc.mono h01) (hc'.mono h01)
    (c'' := c.enlarge X) (hc.mono h01) hr d hr' d' hX d ht' hB hB'
    (fun ζ hζ x => (hBρ ζ hζ x).trans h01) (fun ζ hζ x => (hBρ' ζ hζ x).trans h01) (by norm_num) hJ
  have hkC (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (ζ) (hζ : ζ ∈ B₀) :
      Keeps (N := hr.counted d) (N' := hX.counted d) V₀.ends
        {p | R c.datum (c.enlarge X).datum 1 η p.1 p.2}
        ((V₀.equation (Q.metric l)).add fun _ => Q.form l + (2 : ℝ) • ζ) := by
    obtain ⟨hkb, hks, F, θ', hF, -, hFx, hFθ, hFb⟩ := hQk l hl
    have h5 := h₂ (L := K) (L' := k l) hkb.symm (by norm_num [hKb])
      ((hks.mono (by linarith)).of_le (by norm_num)) hFx hFθ hFb (c := c) (c' := c.enlarge X)
      (hc.mono (by linarith)) (hc.mono (by linarith)) hr d hX d (ζ := (2 : ℝ) • ζ)
      ((hB₀.isForm hζ).const_smul 2) ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans
        (hB₀.tsupport_subset hζ)) fun x => (norm_smul (2 : ℝ) (ζ x)).trans_le
          (((mul_le_mul_of_nonneg_left (hBρ₀ ζ hζ x) (norm_nonneg _))).trans (by simpa using h02))
    rw [hF] at h5
    exact h5 ((hk l hl).1 ζ hζ)
  -- the composite is the map of the joined cylinder
  have hJ' : SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
      (N'' := hX.counted d) V V' {p | R c.datum (c.enlarge X).datum 1 η p.1 p.2} ht' B B' 21 42 :=
    fun J hJ a ha => hJC J hJ a ⟨ha.1, ha.2.trans (by norm_num)⟩
  let J := (P.joint L L' pos_radius).change c c' (c.enlarge X)
  have hJr : (21 : ℝ) ≤ J.radius := le_refl (21 : ℝ)
  obtain ⟨g, hg⟩ := hJ'.exists_isMapOf hB hB' J hJr (a := 0) (s := 0) (by simp) (.inl rfl)
  obtain ⟨χ₀, hχ₀⟩ := hJ'.areHomotopic_comp le_rfl hB hB' J hJr hF hG hg
  obtain ⟨θ', hθ'⟩ := SliceDatum.Line.exists_isFlat_change (V := P.toLine M) (V' := P.toLine K)
    hEθ c (c.enlarge X)
  obtain ⟨χ, hχ⟩ := hθ'.exists_hasSign (N := hr.counted d) (N' := hX.counted d)
  obtain ⟨m, hm, hgm⟩ := exists_areHomotopic_of_path (L := L) (L' := L') (K := K) (c := c)
    (c' := c') (c'' := c.enlarge X) (hr := hr) (d := d) (hr' := hr') (d' := d') (hr'' := hX)
    (d'' := d) (hc := ht') (B := B) (B' := B') (B₀ := B₀) hJC hB hB' (E := E) hEx hEθ hχ (Q := Q) hQ
    hQc hE.symm hEb ⟨hQ1, hQ1'⟩ hB₀ hkC (g := g) hg
  have hk1 (ζ) (hζ : ζ ∈ B₀) : Keeps (N := hr.counted d) (N' := X.datum) V₀.ends univ
      ((V₀.equation 1).add fun _ => (2 : ℝ) • ζ) := by
    have h6 := (hk 1 ⟨zero_le_one, le_rfl⟩).1 ζ hζ
    rwa [hQ1, hQ1', zero_add] at h6
  obtain ⟨χ', hχ'⟩ := P.exists_isComplexSign (L := K) (hr := hr) (d := d) (hr' := hX) (d' := d)
  have hXm : CountedDatum.AreHomotopic {p | R (hr.counted d).toSliceDatum X.datum.toSliceDatum 1 η
      p.1 p.2} X.map (χ' • m) := hf.elim
    (fun hf => hβm (hc.mono h03) hf hB₀ (fun ζ hζ x => (hBρ₀ ζ hζ x).trans h03)
      (fun l hl => (hk l hl).2) hk1 hm hχ')
    fun hA => h₅ hK (hs.trans h05) (by norm_num [hKb]) (hc.mono h05) hA hB₀
      (fun ζ hζ x => (hBρ₀ ζ hζ x).trans h05) hm hχ'
  obtain ⟨χ₁, hχ₁⟩ := hgm.exists_smul hXm
  have h7 : CountedDatum.AreHomotopic {p | R (hr.counted d).toSliceDatum X.datum.toSliceDatum 1 η
      p.1 p.2} (χ₁ • χ₁ • X.map) (χ₁ • χ₀ • G ∘ₗ F) := (hχ₁.symm.trans hχ₀).smul χ₁
  exact ⟨χ₁ * χ₀, by rwa [smul_smul, smul_smul, Int.units_mul_self, one_smul] at h7⟩

end IsWideControl

end DataPath

end FurtherProofs.MonopoleKnot
