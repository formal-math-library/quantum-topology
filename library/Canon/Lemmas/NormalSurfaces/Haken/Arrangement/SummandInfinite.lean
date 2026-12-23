/-
The components of the lift of a proper summand are infinite.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandLift

/-!
# Infinite components of lifted summands

A component of the first summand either runs along a trace, so it has the flags beside the whole
trace curve, or all flags of a component of the surface of `x` have named pieces.  When the
surface of `x` is connected and the second summand is not zero the latter is impossible in the
lift, so when no trace closes up there, every component of the lifted summand is infinite.

## Main results

* `NormalSurfaces.Haken.Naming.infinite_or_forall_piece`: the two cases.
* `NormalSurfaces.Haken.Naming.IsSummand.exists_piece_eq_false`: a second summand that is not
  zero has a piece.
* `NormalSurfaces.Haken.Naming.infinite_class_lift_summand`: infinite components.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x y : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The flag of `y` beside a trace lies in the tetrahedron of the trace. -/
theorem tetrahedron_summandFlag {φ : CellFlag x} {h : ℕ} (hh : h / 2 < edgeCount y φ.edge) :
    (summandFlag φ h hh).tetrahedron = φ.tetrahedron := by
  unfold summandFlag flagAt
  split_ifs <;> rfl

/-- The flags of one tetrahedron are finitely many. -/
theorem finite_setOf_tetrahedron_eq (x : τ × Fin 10 → ℕ) (t : τ) :
    {φ : CellFlag x | φ.tetrahedron = t}.Finite := by
  let e : CellFlag (fun p : Unit × Fin 10 => x (t, p.2)) → CellFlag x := fun φ =>
    ⟨t, φ.face, φ.corner, φ.far, φ.index, φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far,
      φ.index_lt⟩
  refine (Set.finite_range e).subset fun φ hφ => ?_
  obtain rfl : φ.tetrahedron = t := hφ
  exact ⟨⟨(), φ.face, φ.corner, φ.far, φ.index, φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far,
    φ.index_lt⟩, rfl⟩

/-- One flag of `y` is beside finitely many places. -/
theorem finite_summandFlag_eq (ψ : CellFlag y) :
    {p : CellFlag x × ℕ | ∃ hh, summandFlag p.1 (summandRegion p.2) hh = ψ}.Finite := by
  refine ((finite_setOf_tetrahedron_eq x ψ.tetrahedron).biUnion fun φ _ =>
    (Set.finite_Iio (2 * edgeCount y φ.edge + 1)).image (Prod.mk φ)).subset ?_
  rintro ⟨φ, j⟩ ⟨hh, e⟩
  refine Set.mem_biUnion (x := φ) ((tetrahedron_summandFlag hh).symm.trans (by rw [e]))
    ⟨j, ?_, rfl⟩
  simp only [summandRegion] at hh
  simp only [Set.mem_Iio]
  omega

variable (hy : N.IsSummand y)
  (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
include hy hgy

/-- The flags of `y` beside two traces of one trace curve are in one component. -/
theorem flagSetoid_summandFlag {p q : CellFlag x × ℕ} (h : N.TraceStep p q)
    (hp : summandRegion p.2 / 2 < edgeCount y p.1.edge)
    (hq : summandRegion q.2 / 2 < edgeCount y q.1.edge) :
    flagSetoid (endPerm y) (sidePerm y) (g.sheetPerm hgy)
      (summandFlag p.1 _ hp) (summandFlag q.1 _ hq) := by
  obtain ⟨φ, j⟩ := p
  have ht := h.isTrace.1
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only at *
  · rw [summandFlag_endFlip hy (surrounds_summandRegion hc) (odd_summandRegion j) hp hq]
    exact flagSetoid_apply₀ _ _ _ _
  · have e := summandRegion_traceHeight ht
    simp only [e] at hq ⊢
    rw [summandFlag_sideFlip hy (odd_summandRegion j) hp hq]
    exact flagSetoid_apply₁ _ _ _ _
  · rw [summandFlag_sheetFlip hgy hp hq]
    exact flagSetoid_apply₂ _ _ _ _

/-- A component of the first summand beside no trace gives a component of the surface of `x`
with all its pieces named. -/
private theorem forall_piece_of_not_meet {ψ : CellFlag y}
    (hmeet : ∀ (p : CellFlag x × ℕ) (hp : summandRegion p.2 / 2 < edgeCount y p.1.edge),
      N.IsTrace p.1 p.2 → ¬ flagSetoid (endPerm y) (sidePerm y) (g.sheetPerm hgy) ψ
        (summandFlag p.1 _ hp)) :
    ∃ φ, ∀ χ, flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ χ → N.piece χ = true := by
  set R := flagSetoid (endPerm y) (sidePerm y) (g.sheetPerm hgy) with hR
  let K : CellFlag x → Prop := fun φ => ∃ h, Odd h ∧ N.IsRegion φ h ∧
    ∃ hh, R ψ (summandFlag φ h hh)
  have flat : ∀ {φ h}, Odd h → N.IsRegion φ h → (∃ hh, R ψ (summandFlag φ h hh)) →
      ∀ s, flagHeight (N.names s) φ = h := by
    rintro φ h ho hr ⟨hh, hrel⟩ s
    by_contra hne
    obtain ⟨i, rfl⟩ := ho
    have key : ∀ j, N.IsTrace φ j → ¬summandRegion j = 2 * i + 1 := fun j hj e => by
      revert hh hrel
      rw [← e]
      exact fun hh hrel => hmeet (φ, j) hh hj hrel
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ht⟩ := hr.2
      exact key (2 * i) ⟨⟨s, by omega⟩, t, by omega⟩ (by simp [summandRegion])
    · exact key (2 * i + 1) ⟨hr.1, s, hgt⟩ (by simp [summandRegion]; omega)
  have hK₀ : ∀ φ, K φ → K φ.endFlip := by
    rintro φ ⟨h, ho, hr, hh, hrel⟩
    have hf := flat ho hr ⟨hh, hrel⟩
    have hs : Surrounds φ N.piece N.arc h := ⟨min_le_of_left_le (hf 0).le,
      le_max_of_le_left (hf 0).ge⟩
    have hr' := (isRegion_endFlip hs).2
    refine ⟨h, ho, hr', hy.half_lt hr' ho, ?_⟩
    rw [summandFlag_endFlip hy hs ho hh]
    exact Setoid.trans' R hrel (flagSetoid_apply₀ _ _ _ _)
  have hK₁ : ∀ φ, K φ → K φ.sideFlip := by
    rintro φ ⟨h, ho, hr, hh, hrel⟩
    have hf := flat ho hr ⟨hh, hrel⟩
    have hst : N.SideStep (φ, h) (φ.sideFlip, sideHeight φ (N.total φ) h) :=
      ⟨⟨min_le_of_left_le (hf 0).le, le_max_of_le_left (hf 0).ge⟩, rfl⟩
    have hr' := (isRegion_of_sideStep hst).2
    have hpar := N.odd_iff_of_patch (p := (φ, h))
      (q := (φ.sideFlip, sideHeight φ (N.total φ) h)) (.rel _ _ (Or.inr (Or.inl hst)))
    dsimp only at hpar hr'
    have ho' := hpar.1 ho
    refine ⟨_, ho', hr', hy.half_lt hr' ho', ?_⟩
    rw [summandFlag_sideFlip hy ho hh]
    exact Setoid.trans' R hrel (flagSetoid_apply₁ _ _ _ _)
  have hK₂ : ∀ φ, K φ → K (g.sheetFlip hx φ) := by
    rintro φ ⟨h, ho, hr, hh, hrel⟩
    have hf := flat ho hr ⟨hh, hrel⟩
    have hst : N.SheetStep (φ, h) (g.sheetFlip hx φ, h) :=
      ⟨⟨min_le_of_left_le (hf 1).le, le_max_of_le_left (hf 1).ge⟩, rfl⟩
    have hr' := (isRegion_of_sheetStep hst).2
    dsimp only at hr'
    refine ⟨h, ho, hr', hy.half_lt hr' ho, ?_⟩
    rw [summandFlag_sheetFlip hgy hh]
    exact Setoid.trans' R hrel (flagSetoid_apply₂ _ _ _ _)
  obtain ⟨φ₀, hh₀, ho₀, e₀⟩ := exists_summandFlag_piece (N := N) hy ψ
  have hφ₀ : K φ₀ := ⟨_, ho₀,
    isRegion_of_surrounds (a := 0) (b := 2) (surrounds_self _ N.piece N.point).1, hh₀, by
      rw [e₀]⟩
  refine ⟨φ₀, fun χ hχ => ?_⟩
  have hiff : ∀ {r : CellFlag x → CellFlag x}, (∀ φ, r (r φ) = φ) → (∀ φ, K φ → K (r φ)) →
      ∀ φ, K φ ↔ K (r φ) := fun hinv h φ => ⟨h φ, fun hr => hinv φ ▸ h _ hr⟩
  have hclosed : K φ₀ = K χ := flagSetoid_le (r := Setoid.ker K)
    (fun φ => propext (hiff (g.isFlagSurface hx).invol₀ hK₀ φ))
    (fun φ => propext (hiff (g.isFlagSurface hx).invol₁ hK₁ φ))
    (fun φ => propext (hiff (g.isFlagSurface hx).invol₂ hK₂ φ)) hχ
  obtain ⟨h, ho, hr, hrel⟩ := hclosed.mp hφ₀
  have hodd : Odd (flagHeight N.piece χ) := by
    rw [show flagHeight N.piece χ = h from flat ho hr hrel 0]
    exact ho
  have he := (odd_stackHeight_iff _ _).1 hodd
  unfold edgeStack at he
  rw [dif_pos χ.index_lt_edgeCount, χ.flagAt_edge] at he
  exact he

/-- **A component of the first summand is infinite or a component of the surface of `x` has all
its pieces named.** -/
theorem infinite_or_forall_piece
    (hinf : ∀ p : CellFlag x × ℕ, N.IsTrace p.1 p.2 → {q | N.traceSetoid p q}.Infinite)
    (ψ : CellFlag y) :
    {χ | flagSetoid (endPerm y) (sidePerm y) (g.sheetPerm hgy) ψ χ}.Infinite ∨
      ∃ φ, ∀ χ, flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ χ →
        N.piece χ = true := by
  classical
  set R := flagSetoid (endPerm y) (sidePerm y) (g.sheetPerm hgy) with hR
  by_cases hmeet : ∃ (p : CellFlag x × ℕ) (hp : summandRegion p.2 / 2 < edgeCount y p.1.edge),
      N.IsTrace p.1 p.2 ∧ R ψ (summandFlag p.1 _ hp)
  · obtain ⟨p, hp, htr, hrel⟩ := hmeet
    refine Or.inl fun hfin => hinf p htr ((hfin.biUnion fun χ _ =>
      finite_summandFlag_eq (x := x) χ).subset fun q hq => ?_)
    let cls : CellFlag x × ℕ → Option (Quotient R) := fun q =>
      if hh : summandRegion q.2 / 2 < edgeCount y q.1.edge then
        some ⟦summandFlag q.1 _ hh⟧ else none
    have hcls : ∀ a b, N.traceSetoid a b → cls a = cls b := by
      intro a b hab
      induction hab with
      | rel a b h =>
        have ha := hy.half_lt h.isTrace.1.isRegion_summandRegion (odd_summandRegion _)
        have hb := hy.half_lt h.isTrace.2.isRegion_summandRegion (odd_summandRegion _)
        simp only [cls, dif_pos ha, dif_pos hb]
        exact congrArg some (Quotient.sound (flagSetoid_summandFlag hy hgy h ha hb))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have he := hcls p q hq
    simp only [cls, dif_pos hp] at he
    split at he
    next hh =>
      exact Set.mem_biUnion
        (Setoid.trans' R hrel (Quotient.exact (Option.some.inj he))) ⟨hh, rfl⟩
    next => simp at he
  · push Not at hmeet
    exact Or.inr (forall_piece_of_not_meet hy hgy hmeet)

omit hgy

/-- A second summand that is not zero has a piece. -/
theorem IsSummand.exists_piece_eq_false {z : τ × Fin 10 → ℕ} (hyz : y + z = x) (hz : z ≠ 0) :
    ∃ φ, N.piece φ = false := by
  by_contra hall
  push Not at hall
  refine hz (funext fun ⟨t, k⟩ => ?_)
  obtain ⟨a, b, hab⟩ := (by decide : ∀ k : Fin 10, ∃ a b : Fin 4, arcNumber k a b ≠ 0) k
  have hab' : a ≠ b := by rintro rfl; simp [arcNumber] at hab
  obtain ⟨e, hae, hbe⟩ :=
    (by decide : ∀ a b : Fin 4, ∃ e, a ≠ e ∧ b ≠ e) a b
  have hcount : arcSum y (t, a) b = arcSum x (t, a) b := by
    rw [← hy t a b e hab' hae hbe, count_congr (v := fun _ => true) fun i hi => by
      rw [cornerStack_eq N.piece hab' hae hbe hi]
      exact Bool.eq_true_of_not_eq_false (hall _)]
    simp
  have hzero : arcSum z (t, a) b = 0 := by
    have h := arcSum_add y z (t, a) b
    rw [hyz] at h
    omega
  have h := Finset.sum_eq_zero_iff.1 hzero k (Finset.mem_univ k)
  simpa [hab] using h

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)
include hgy

/-- **Every component of the lift of a proper summand is infinite**, when the surface of `x` is
connected and no trace closes up in the lift. -/
theorem infinite_class_lift_summand
    (hconn : FlagSurface.IsConnected (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hother : ∃ φ, N.piece φ = false)
    (hinf : ∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsTrace p.1 p.2 →
      {q | (N.lift hκ).traceSetoid p q}.Infinite)
    (ψ : CellFlag (liftCoordinates G y)) :
    {χ | flagSetoid (endPerm (liftCoordinates G y)) (sidePerm (liftCoordinates G y))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hgy)) ψ χ}.Infinite := by
  refine (infinite_or_forall_piece
    (IsSummand.lift hκ hy) (lift_matching hκ hgy) hinf ψ).resolve_right ?_
  rintro ⟨φ₀, hall⟩
  let K : CellFlag x → Prop := fun φ => ∃ χ, flagSetoid (endPerm (liftCoordinates G x))
    (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) φ₀ χ ∧
      flagBelow χ = φ
  have hK : ∀ (r : CellFlag x → CellFlag x)
      (R : CellFlag (liftCoordinates G x) → CellFlag (liftCoordinates G x)),
      (∀ φ, r (r φ) = φ) → (∀ χ, flagBelow (R χ) = r (flagBelow χ)) →
      (∀ χ, flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) χ (R χ)) →
      ∀ φ, K φ ↔ K (r φ) := by
    intro r R hinv hbelow hrel
    have h : ∀ φ, K φ → K (r φ) := by
      rintro φ ⟨χ, hχ, rfl⟩
      exact ⟨R χ, Setoid.trans' _ hχ (hrel χ), hbelow χ⟩
    exact fun φ => ⟨h φ, fun hr => hinv φ ▸ h _ hr⟩
  obtain ⟨φ₁, hφ₁⟩ := hother
  have hclosed : K (flagBelow φ₀) = K φ₁ := flagSetoid_le (r := Setoid.ker K)
    (fun φ => propext (hK (endPerm x) _ (g.isFlagSurface hx).invol₀ (fun _ => rfl)
      (flagSetoid_apply₀ _ _ _) φ))
    (fun φ => propext (hK (sidePerm x) _ (g.isFlagSurface hx).invol₁ flagBelow_sideFlip
      (flagSetoid_apply₁ _ _ _) φ))
    (fun φ => propext (hK (g.sheetPerm hx) _ (g.isFlagSurface hx).invol₂ (fun _ => rfl)
      (flagSetoid_apply₂ _ _ _) φ))
    (hconn (flagBelow φ₀) φ₁)
  obtain ⟨χ, hχ, rfl⟩ := hclosed.mp ⟨φ₀, Setoid.refl' _ φ₀, rfl⟩
  exact Bool.false_ne_true (hφ₁.symm.trans (hall χ hχ))

end NormalSurfaces.Haken.Naming
