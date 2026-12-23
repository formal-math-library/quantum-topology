/-
Limits of monopoles on moving cylinders between changed data.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Control
import Canon.Lemmas.MonopoleFloer.Lines.JointPath
import Canon.Lemmas.MonopoleFloer.Lines.MovingEquations
import Canon.Lemmas.MonopoleFloer.Lines.ToItself
import Canon.Lemmas.MonopoleFloer.Lines.UniqueJoints

/-!
# Controlled limits on moving cylinders

Relations which control the limits of monopoles near one time of a path of data hold for monopoles
on moving cylinders between changed data, if these are near the path.  They also hold on joined
moving cylinders, and on the other side of an isomorphism.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_relation`
* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_keeps_of_transport`
* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_keepsJoints`
-/

open MonopoleFloer Set Manifold Filter
open Real (smoothTransition)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Small forms on both lines are small forms on the joined line. -/
theorem Joint.norm_le_of_mem_forms {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'}
    {V' : D'.Line D'' f' f''} (J : V.Joint V') {B B' : Set (ℝ × Y → PairSpace)} {ρ : ℝ}
    (hB : ∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) (hB' : ∀ ζ ∈ B', ∀ x, ‖ζ x‖ ≤ ρ) {ζ : ℝ × Y → PairSpace}
    (hζ : ζ ∈ J.forms B B') (x : ℝ × Y) : ‖ζ x‖ ≤ ρ := by
  obtain ⟨-, ⟨ξ, hξ, h1⟩, ξ', hξ', h2⟩ := hζ
  rcases lt_or_ge (J.neck.time x) J.radius with h | h
  · have h3 : x ∈ J.neck.left.target := J.neck.isNeckHalf_left.target_eq ▸ h
    rw [← J.neck.left.right_inv h3, h1 _ (J.neck.left.map_target h3)]
    exact hB ξ hξ _
  · have h3 : x ∈ J.neck.right.target := J.neck.isNeckHalf_right.target_eq ▸
      (by linarith [J.neck.pos] : -J.neck.time x < J.radius)
    rw [← J.neck.right.right_inv h3, h2 _ (J.neck.right.map_target h3)]
    exact hB' ξ' hξ' _

section Carry

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {N N' : CountedDatum}
  {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {V V' : N.Line N'.toSliceDatum f f'} {F : V'.bundle.Transport V.bundle} {θ}

/-- Monopoles on a line are monopoles on an isomorphic one, with the forms that correspond to each
other. -/
private theorem exists_isSolution_of_isFlat (hF : F.IsFlat V'.ends V.ends θ)
    {ζ₀ ζ : ℝ × Y → PairSpace}
    (h₀ : ∀ x, F.value x (V.base (F.map x) + ζ₀ (F.map x)) = V'.base x) {v : ℝ × Y → PairSpace}
    {a : N.CriticalClass} {b : N'.CriticalClass} {j : ℤ}
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd V.ends) (SpincBundle.Continuation.limits a b))
    (hs : (V.bundle.problem ((V.equation F.metric).add fun _ => ζ₀ + ζ)).IsSolution ((), v))
    (hd : (V.bundle.problem ((V.equation F.metric).add fun _ => ζ₀ + ζ)).HasDimension ((), v) j) :
    let Q := (V'.equation 1).add fun _ x => F.value x (ζ (F.map x))
    ∃ u ∈ withLimits (SpincBundle.Ends.toEnd V'.ends) (SpincBundle.Continuation.limits a b),
      (V'.bundle.problem Q).IsSolution ((), u) ∧ (V'.bundle.problem Q).HasDimension ((), u) j := by
  have h1 := SpincBundle.Transport.IsFlat.relates_equation hF
  refine ⟨F.carry v, hF.isSolution_carry (Q := (V.equation F.metric).add fun _ => ζ₀ + ζ)
    ⟨rfl, rfl, fun {u} x hu => ?_⟩ hv hs hd⟩
  refine (congrArg₂ (· + · + F.value x (ζ (F.map x))) (h1.term_eq x hu) (h₀ x).symm).trans ?_
  rw [← map_add, ← map_add]
  refine congrArg (F.value x) ?_
  show _ = (SpincBundle.Ends.equation V.ends F.metric).term u (F.map x) + V.base (F.map x) +
    (ζ₀ (F.map x) + ζ (F.map x))
  abel

/-- Monopoles on a joined line are monopoles on every other one with a neck of the same length. -/
private theorem Joint.exists_isSolution {N'' : CountedDatum} {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {V' : N'.Line N''.toSliceDatum f' f''} (J J' : V.Joint V') (h : J'.radius = J.radius)
    {c : N'.Slice → Fin 3 → ℝ} {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)}
    {β : ℝ → ℝ} {B B' : Set (ℝ × Y → PairSpace)} {ζ : ℝ × Y → PairSpace} (hζ : ζ ∈ J.forms B B')
    {v : ℝ × Y → PairSpace} {a : N.CriticalClass} {b : N''.CriticalClass} {j : ℤ}
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd J.line.ends) (SpincBundle.Continuation.limits a b))
    (hs : (J.line.bundle.problem
      ((J.equation hc β).add fun _ => (2 : ℝ) • ζ)).IsSolution ((), v))
    (hd : (J.line.bundle.problem
      ((J.equation hc β).add fun _ => (2 : ℝ) • ζ)).HasDimension ((), v) j)
    {Q : Equation J'.line.frame} (hQ : Q = J'.equation hc β) :
    ∃ ζ' ∈ J'.forms B B', ∃ u ∈ withLimits (SpincBundle.Ends.toEnd J'.line.ends)
      (SpincBundle.Continuation.limits a b),
      (J'.line.bundle.problem (Q.add fun _ => (2 : ℝ) • ζ')).IsSolution ((), u) ∧
      (J'.line.bundle.problem (Q.add fun _ => (2 : ℝ) • ζ')).HasDimension ((), u) j := by
  subst hQ
  obtain ⟨F, θ, hF, hFe, hFB⟩ := J.exists_isFlat J' h
  have h1 := hFe hc β
  have h2 : F.Relates ((J'.equation hc β).add fun _ => (2 : ℝ) • fun x => F.value x (ζ (F.map x)))
      ((J.equation hc β).add fun _ => (2 : ℝ) • ζ) := by
    refine ⟨h1.metric_eq_one, h1.metric_eq, fun {u} x hu => ?_⟩
    refine (congrArg (· + (2 : ℝ) • F.value x (ζ (F.map x))) (h1.term_eq x hu)).trans ?_
    rw [← map_smul, ← map_add]
    rfl
  exact ⟨_, hFB ζ hζ, F.carry v, SpincBundle.Transport.IsFlat.isSolution_carry hF h2 hv hs hd⟩

end Carry

end SliceDatum.Line

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] (P : DataPath Y X) {s s' s'' : X}

/-- Intervals of length one cover an interval. -/
theorem Icc_subset_iUnion {a b : ℝ} {m : ℕ} (h : b - a ≤ m) (hm : 0 < m) :
    Icc a b ⊆ ⋃ i : Fin m, Icc (a + i) (a + i + 1) := by
  intro x hx
  have h1 := Nat.le_ceil (x - a)
  have h2 : ⌈x - a⌉₊ ≤ m := Nat.ceil_le.2 (by linarith [hx.2])
  rcases h3 : ⌈x - a⌉₊ with _ | n
  · rw [h3] at h1
    exact mem_iUnion.2 ⟨⟨0, hm⟩, by constructor <;> simp at h1 ⊢ <;> linarith [hx.1]⟩
  · have h4 := Nat.ceil_lt_add_one (a := x - a) (by linarith [hx.1])
    rw [h3] at h1 h2 h4
    push_cast at h1 h4
    exact mem_iUnion.2 ⟨⟨n, h2⟩, by constructor <;> simp <;> linarith⟩

/-- Intervals of length one cover two intervals. -/
private theorem exists_union_subset_iUnion {a b a' b' : ℝ} {m : ℕ} (h : b - a ≤ m)
    (h' : b' - a' ≤ m) (hm : 0 < m) :
    ∃ k : Fin (m + m) → ℝ, Icc a b ∪ Icc a' b' ⊆ ⋃ i, Icc (k i) (k i + 1) := by
  refine ⟨Fin.append (fun i => a + i) fun i => a' + i, union_subset (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (Icc_subset_iUnion h hm hx)
    exact mem_iUnion.2 ⟨Fin.castAdd m i, by rwa [Fin.append_left]⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (Icc_subset_iUnion h' hm hx)
    exact mem_iUnion.2 ⟨Fin.natAdd m i, by rwa [Fin.append_right]⟩

/-- Forms on a joined line act during intervals of length one. -/
theorem exists_tsupport_subset {P : DataPath Y X} {L : TimeLine s s'} {L' : TimeLine s' s''} {m : ℕ}
    (hm : 2 * L.bound ≤ m) (hm' : 2 * L'.bound ≤ m) {r : ℝ} (hr : 0 < r) {c : (P.datum s).Change}
    {c' : (P.datum s').Change} {c'' : (P.datum s'').Change} {B B' : Set (ℝ × Y → PairSpace)}
    (hB : (P.line L).IsFormRange (P.toLine L).core B)
    (hB' : (P.line L').IsFormRange (P.toLine L').core B') {ζ : ℝ × Y → PairSpace}
    (hζ : ζ ∈ ((P.joint L L' hr).change c c' c'').forms B B') :
    ∃ k : Fin (m + m) → ℝ, tsupport ((2 : ℝ) • ζ) ⊆ (⋃ i, Icc (k i) (k i + 1)) ×ˢ univ := by
  let J := (P.joint L L' hr).change c c' c''
  let e := L'.bound + 20 + r + 3
  let e' := L.bound + 20 + r + 3
  obtain ⟨k, hk'⟩ := exists_union_subset_iUnion (a := -L.bound - e) (b := L.bound - e)
    (a' := -L'.bound + e') (b' := L'.bound + e') (m := m) (by linarith) (by linarith)
    (Nat.cast_pos.1 (lt_of_lt_of_le (by linarith [L.one_le_bound]) hm))
  refine ⟨k, ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans
    (((J.isFormRange_forms hB hB').tsupport_subset hζ).trans (union_subset ?_ ?_))).trans
      (prod_mono_left hk')⟩
  · rintro _ ⟨p, ⟨⟨h5, h6⟩, -⟩, rfl⟩
    change -L.bound ≤ p.1 at h5
    change p.1 ≤ L.bound at h6
    exact ⟨.inl (show p.1 + -e ∈ _ from ⟨by linarith, by linarith⟩), trivial⟩
  · rintro _ ⟨p, ⟨⟨h5, h6⟩, -⟩, rfl⟩
    change -L'.bound ≤ p.1 at h5
    change p.1 ≤ L'.bound at h6
    exact ⟨.inr (show p.1 + e' ∈ _ from ⟨by linarith, by linarith⟩), trivial⟩

namespace IsWideControl

open SpincBundle.Continuation (Keeps IsMapOf limits)

variable {P} {t : X} {η : ℝ}
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}
  (hR : P.IsWideControl t R) (hη : 0 < η)
include hR hη

/-- Monopoles of near equations with one more small form have controlled limits. -/
private theorem exists_of_isNearTerm (n k : ℕ) : ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'} {m : ℕ},
    L.IsSlow t ρ m → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}
      (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {Q : (P.line L).Family Unit},
      let W : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
        ((P.toLine L).change c c').ends
      Q.metric () = 1 → Q.HasNecks W →
      P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) →
      ∀ {ζ : ℝ × Y → PairSpace} {u : Fin k → ℝ}, (P.line L).IsForm ζ →
        tsupport ζ ⊆ (⋃ i, Icc (u i) (u i + 1)) ×ˢ univ → (∀ x, ‖ζ x‖ ≤ ρ) →
        ∀ {a b v} {j : ℤ}, |j| ≤ 2 →
          v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b) →
          ((P.line L).problem ((Q.equation ()).add fun _ => ζ)).IsSolution ((), v) →
          ((P.line L).problem ((Q.equation ()).add fun _ => ζ)).HasDimension ((), v) (-j) →
            R c.datum c'.datum j η a b := by
  obtain ⟨ρ, hρ, h⟩ := hR.of_solution (n + k) hη
  obtain ⟨δ, hδ, h'⟩ := P.exists_isNearTerm_add_of_subset (Λ := Unit) t k (half_pos hρ)
  refine ⟨min (ρ / 2) δ, lt_min (half_pos hρ) hδ, ?_⟩
  intro s s' L m hL c c' hr d hr' d' Q W hQ1 hQ hn ζ u hζ hu hζδ a b v j hj hv hs hd
  have e1 : min (ρ / 2) δ ≤ ρ := (min_le_left _ _).trans (half_le_self hρ.le)
  have e2 : min (ρ / 2) δ ≤ δ := min_le_right _ _
  have h1 := h' (fun τ => (hL.norm_sub_le τ).trans e2) hn hζ hu fun x => (hζδ x).trans e2
  have h2 (v x) : (Q.addForm (contDiff_const (c := 1)) hζ).term () v x = Q.term () v x + ζ x :=
    (Q.addForm_term contDiff_const hζ () v x).trans (by rw [one_smul])
  have h3 : ((Q.equation ()).add fun _ => ζ) =
      (Q.addForm (contDiff_const (c := 1)) hζ).equation () :=
    congrArg (Equation.mk _) (funext₂ fun v x => (h2 v x).symm)
  rw [h3] at hs hd
  refine h L (fun τ => ⟨(hL.norm_sub_le τ).trans e1, (hL.norm_deriv_le τ).trans e1⟩) hr d hr' d'
    (Q := Q.addForm (contDiff_const (c := 1)) hζ) hQ1 (hQ.addForm _ hζ).toIsCylindrical
    ?_ hj hv hs hd
  rw [funext₂ h2]
  exact h1.mono (by linarith [min_le_left (ρ / 2) δ]) le_rfl

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The limits of monopoles on moving cylinders** are controlled. -/
theorem exists_relation (m : ℕ) : ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'}, 2 * L.bound ≤ m →
    L.IsSlow t ρ m → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
      P.IsNearChange ρ c' → ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d'
        {ζ : ℝ × Y → PairSpace}, (P.line L).IsForm ζ → tsupport ζ ⊆ (P.toLine L).core →
        (∀ x, ‖ζ x‖ ≤ ρ) →
        let V := (P.toLine L).change c c'
        ∀ {a b v} {j : ℤ}, |j| ≤ 2 →
          v ∈ withLimits (SpincBundle.Ends.toEnd V.ends)
            (limits (N := hr.counted d) (N' := hr'.counted d') a b) →
          (V.bundle.problem ((V.equation 1).add fun _ => ζ)).IsSolution ((), v) →
          (V.bundle.problem ((V.equation 1).add fun _ => ζ)).HasDimension ((), v) (-j) →
            R c.datum c'.datum j η a b := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  obtain ⟨ρ, hρ, h⟩ := hR.exists_of_isNearTerm hη (m + 2) m
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L hm hL c c' hc hc' hr d hr' d' ζ hζ hζs hζρ V a b v j hj hv hs hd
  obtain ⟨Z, hZ, hZG, hZf, -⟩ := V.ends.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  obtain ⟨Q, hQ, hQe, -⟩ := V.exists_family (Q := Z) hZ.posDef
    fun l x _ => ⟨by rw [hZG]; rfl, by rw [hZf]; rfl⟩
  have h1 : Q.equation () = V.equation 1 := by
    rw [hQe, hZG, hZf]
    exact congrArg (Equation.mk _) (funext fun _ => add_zero _)
  rw [← h1] at hs hd
  have h2 := isNearTerm_equation hL hc hc'
  rw [← h1] at h2
  have h3 : 0 < m := Nat.cast_pos.1 (lt_of_lt_of_le (by linarith [L.one_le_bound]) hm)
  exact h hL hr d hr' d' (congrArg Equation.metric h1) hQ.hasNecks h2 hζ
    (hζs.trans (prod_mono_left (Icc_subset_iUnion (by
      show L.bound - -L.bound ≤ m
      linarith) h3))) hζρ hj hv hs hd

/-- The limits of monopoles are controlled on the other side of an isomorphism, too. -/
theorem exists_keeps_of_transport (m : ℕ) : ∃ ρ > 0, ∀ {s s'} {L L' : TimeLine s s'},
    L.bound = L'.bound → 2 * L.bound ≤ m → L'.IsSlow t ρ m →
      ∀ {F : (P.line L').Transport (P.line L)} {θ ζ₀}, (∀ x, F.map x = x) →
        F.IsFlat (P.toLine L').cylinders (P.toLine L).cylinders θ →
        (∀ x, F.value x ((P.toLine L).base x + ζ₀ x) = (P.toLine L').base x) →
        ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
          P.IsNearChange ρ c' → ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d'
            {ζ : ℝ × Y → PairSpace}, (P.line L).IsForm ζ → tsupport ζ ⊆ (P.toLine L).core →
            (∀ x, ‖ζ x‖ ≤ ρ) →
            let V := (P.toLine L).change c c'
            let Q := (V.equation F.metric).add fun _ => ζ₀ + ζ
            Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends univ Q →
              Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends
                {p | R c.datum c'.datum 1 η p.1 p.2} Q := by
  obtain ⟨ρ, hρ, h⟩ := hR.exists_relation hη m
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L L' hb hm hL' F θ ζ₀ hFx hF hF₀ c c' hc hc' hr d hr' d' ζ hζ hζs hζρ V Q hk
  obtain ⟨θ', hF'⟩ := SliceDatum.Line.exists_isFlat_change (V := P.toLine L') (V' := P.toLine L)
    hF c c'
  refine ⟨hk.mem_allowed, fun {v a b} hv hs hd => ?_⟩
  have h0 (x) : F.value x ((P.toLine L).base (F.map x) + ζ₀ (F.map x)) = (P.toLine L').base x := by
    rw [hFx]
    exact hF₀ x
  obtain ⟨u, h1, h2, h3⟩ := SliceDatum.Line.exists_isSolution_of_isFlat (N := hr.counted d)
    (N' := hr'.counted d') (V := V) (V' := (P.toLine L').change c c') (F := F) hF' (ζ₀ := ζ₀)
    (ζ := ζ) h0 hv hs hd
  have h4 (x : ℝ × Y) (p : PairSpace) : ‖F.value x p‖ = ‖p‖ :=
    ((turnIsometry (F.phase x)).norm_map _).trans ((F.rotation.target (F.map x)).norm_map p)
  have h5 : Function.support (fun x => F.value x (ζ (F.map x))) ⊆ Function.support ζ :=
    fun x hx h => hx ((congrArg (F.value x) ((congrArg ζ (hFx x)).trans h)).trans (map_zero _))
  refine @h s s' L' (hb ▸ hm) hL' c c' hc hc' hr d hr' d' (fun x => F.value x (ζ (F.map x)))
    (F.isForm_value_iff.2 hζ) ((closure_mono h5).trans (hζs.trans ?_))
    (fun x => (h4 x _).trans_le (hζρ _)) a b u 1 (by norm_num) h1 h2 h3
  show Icc (-L.bound) L.bound ×ˢ univ ⊆ Icc (-L'.bound) L'.bound ×ˢ univ
  rw [hb]

/-- **The limits of monopoles on joined moving cylinders** are controlled. -/
theorem exists_keepsJoints (m : ℕ) : ∃ ρ > 0, ∀ {s s' s''} {L : TimeLine s s'}
    {L' : TimeLine s' s''}, 2 * L.bound ≤ m → 2 * L'.bound ≤ m → L.IsSlow t ρ m → L'.IsSlow t ρ m →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} {c'' : (P.datum s'').Change},
        P.IsNearChange ρ c → P.IsNearChange ρ c' → P.IsNearChange ρ c'' →
        ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' (hr'' : c''.datum.IsRegular) d''
          (hc : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)) {B B'},
          let V := (P.toLine L).change c c'
          let V' := (P.toLine L').change c' c''
          V.bundle.IsFormRange V.core B → V'.bundle.IsFormRange V'.core B' →
          (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) → (∀ ζ ∈ B', ∀ x, ‖ζ x‖ ≤ ρ) → ∀ {r b : ℝ}, 0 < r →
            SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
              (N'' := hr''.counted d'') V V' univ hc B B' r b →
            SliceDatum.Line.KeepsJoints (N := hr.counted d) (N' := hr'.counted d')
              (N'' := hr''.counted d'') V V' {p | R c.datum c''.datum 1 η p.1 p.2} hc B B' r b := by
  obtain ⟨ρ, hρ, h⟩ := hR.exists_of_isNearTerm hη (m + m + 5) (m + m)
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro s s' s'' L L' hm hm' hL hL' c c' c'' hn hn' hn'' hr d hr' d' hr'' d'' hc B B' V V' hB hB'
    hBρ hBρ' r b hr0 hk J hJ a ha u hu ζ hζ
  have hJ0 : 0 < J.radius := hr0.trans_le hJ
  let J₀ : V.Joint V' := (P.joint L L' hJ0).change c c' c''
  refine ⟨(hk J hJ a ha u hu ζ hζ).mem_allowed, fun {v x y} hv hs hd => ?_⟩
  obtain ⟨Z, hZ, -, hZe, -⟩ := J₀.exists_weightFamily hc ha.1
  obtain ⟨ζ', hζ', w, h1, h2, h3⟩ := SliceDatum.Line.Joint.exists_isSolution (N := hr.counted d)
    (N' := hr'.counted d') (N'' := hr''.counted d'') J J₀ rfl (hc := hc) (β := J.weight a u) hζ hv
    hs hd (hZe u)
  obtain ⟨k, h4⟩ := exists_tsupport_subset hm hm' hJ0 hB hB' hζ'
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  have h5 := isNearTerm_joint hL hL' hJ0 hn hn' hn'' hc ha.1 hu
  have h6 := hL.joint hJ0 hL'
  have h7 : ρ / 2 ≤ ρ := half_le_self hρ.le
  refine @h s s'' (L.joint L' hJ0) _ ⟨fun τ => (h6.norm_sub_le τ).trans h7,
    fun τ => (h6.norm_deriv_le τ).trans h7, h6.exists_eq⟩ c c'' hr d hr'' d''
    (Z.comp (f := fun _ : Unit => u) contDiff_const) (congrArg Equation.metric (hZe u))
    (hZ.comp _) (show P.IsNearTerm _ _ _ ρ _ (Z.equation u).term by
      rw [hZe]
      exact h5.mono h7 le_rfl) ((2 : ℝ) • ζ') _ (hζ'.1.const_smul 2) h4 (fun x => ?_) x y w 1
      (by norm_num) h1 h2 h3
  have h9 := J₀.norm_le_of_mem_forms hBρ hBρ' hζ' x
  rw [Pi.smul_apply, norm_smul, Real.norm_two]
  linarith

end IsWideControl

end DataPath

end FurtherProofs.MonopoleKnot
