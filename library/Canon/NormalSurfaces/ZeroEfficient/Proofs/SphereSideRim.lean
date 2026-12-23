/-
Walks of lifted edges in a face meet when their ends alternate round its rim.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideTransport

/-!
# The rim of a face over a subdivided gluing

The lifts at the inner points of the rim of a face follow the numbers of the points round it, so
two walks of lifted edges in the face between alternate points meet.

## Main results

* `NormalSurfaces.exists_mem_support_of_lifted`: the walks meet.
-/

open Equiv Set Finset Geometry Canon Canon.BarycentricChamber

noncomputable section

namespace NormalSurfaces

variable {σ : Type} {K : TetrahedralGluing σ} [DecidableEq K.secondSubdivision.Vertices]
  [Fintype K.secondSubdivision.Vertices]
  {T : SimplicialComplex ℝ (K.secondSubdivision.Vertices → ℝ)} {hfin : T.faces.Finite} {M : ℕ}

/-- The parameter of a point round the rim of a face. -/
def rimParam (a : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  if y (a.succAbove 2) = 0 then y (a.succAbove 1)
  else if y (a.succAbove 0) = 0 then 1 + y (a.succAbove 2) else 2 + y (a.succAbove 0)

section Rim

variable (hT : IsSubdivision T (subdivisionComplex K))
include hT

/-- The parameter of the lift at an inner point of the rim. -/
theorem rimParam_spec (t : σ) {a : Fin 4} {p : Point (2 * M)} (hp : p.OnFace a)
    (hin : ∀ c, p.1 c ≠ 2 * M + 1) :
    rimPoint (rimParam a (edgePos K T hfin M t p)) =
        (fun i => edgePos K T hfin M t p (a.succAbove i)) ∧
      rimParam a (edgePos K T hfin M t p) ∈ Ioo (0 : ℝ) 3 ∧
      rimParam a (edgePos K T hfin M t p) ≠ 1 ∧ rimParam a (edgePos K T hfin M t p) ≠ 2 := by
  obtain ⟨hw, hz⟩ := hp.weights
  obtain ⟨hy, hzero⟩ := edgePos_mem (hfin := hfin) hT t p
  set y := edgePos K T hfin M t p
  have hsum := hy.1.2
  rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three, (hzero a).2 hp, zero_add] at hsum
  have h₀ := hin (a.succAbove 0)
  have h₁ := hin (a.succAbove 1)
  have h₂ := hin (a.succAbove 2)
  have n₀ := hy.1.1 (a.succAbove 0)
  have n₁ := hy.1.1 (a.succAbove 1)
  have n₂ := hy.1.1 (a.succAbove 2)
  have nz : ∀ c, p.1 c ≠ 0 → 0 < y c := fun c hc =>
    lt_of_le_of_ne (hy.1.1 c) fun e => hc ((hzero c).1 e.symm)
  rcases hz with h | h | h
  · have z0 := (hzero _).2 h
    have p1 := nz (a.succAbove 1) (by omega)
    have p2 := nz (a.succAbove 2) (by omega)
    have e : rimParam a y = 1 + y (a.succAbove 2) := by
      rw [rimParam, if_neg p2.ne', if_pos z0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · funext i
      rw [rimPoint, if_neg (by linarith), if_pos (by linarith)]
      fin_cases i <;> simp [z0]
      linarith
    · constructor <;> linarith
    · linarith
    · linarith
  · have z1 := (hzero _).2 h
    have p0 := nz (a.succAbove 0) (by omega)
    have p2 := nz (a.succAbove 2) (by omega)
    have e : rimParam a y = 2 + y (a.succAbove 0) := by
      rw [rimParam, if_neg p2.ne', if_neg p0.ne']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · funext i
      rw [rimPoint, if_neg (by linarith), if_neg (by linarith)]
      fin_cases i <;> simp [z1]
      linarith
    · constructor <;> linarith
    · linarith
    · linarith
  · have z2 := (hzero _).2 h
    have p0 := nz (a.succAbove 0) (by omega)
    have p1 := nz (a.succAbove 1) (by omega)
    have e : rimParam a y = y (a.succAbove 1) := by
      rw [rimParam, if_pos z2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · funext i
      rw [rimPoint, if_pos (by linarith)]
      fin_cases i <;> simp [z2]
      linarith
    · constructor <;> linarith
    · linarith
    · linarith

/-- The parameter follows the numbers round the rim. -/
theorem rimParam_le (t : σ) {a : Fin 4} {p q : Point (2 * M)} (hp : p.OnFace a) (hq : q.OnFace a)
    (hpin : ∀ c, p.1 c ≠ 2 * M + 1) (hqin : ∀ c, q.1 c ≠ 2 * M + 1) (h : p.key a ≤ q.key a) :
    rimParam a (edgePos K T hfin M t p) ≤ rimParam a (edgePos K T hfin M t q) := by
  obtain ⟨hpw, hpz⟩ := hp.weights
  obtain ⟨hqw, hqz⟩ := hq.weights
  have b : ∀ x : Point (2 * M), ∀ c, 0 ≤ edgePos K T hfin M t x c ∧
      edgePos K T hfin M t x c ≤ 1 := fun x c => by
    obtain ⟨hx, -⟩ := edgePos_mem (hfin := hfin) hT t x
    exact ⟨hx.1.1 c, (Finset.single_le_sum (fun i _ => hx.1.1 i) (Finset.mem_univ c)).trans
      hx.1.2.le⟩
  have onEdge : ∀ (x : Point (2 * M)), x.OnFace a → ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      x.1 (a.succAbove k) = 0 →
      ∀ c, c ≠ a.succAbove i → c ≠ a.succAbove j → x.1 c = 0 := by
    intro x hx i j k hij hik hjk hk c hci hcj
    rcases eq_or_ne c a with rfl | hca
    · exact hx
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hca
      obtain rfl : l = k := by
        have hli : l ≠ i := fun e => hci (e ▸ rfl)
        have hlj : l ≠ j := fun e => hcj (e ▸ rfl)
        omega
      exact hk
  have z := fun x : Point (2 * M) => (edgePos_mem (hfin := hfin) hT t x).2
  simp only [Point.key, Point.rimNumber] at h
  simp only [rimParam, z]
  have h₀ := hpin (a.succAbove 0)
  have h₁ := hpin (a.succAbove 1)
  have h₂ := hpin (a.succAbove 2)
  have g₀ := hqin (a.succAbove 0)
  have g₁ := hqin (a.succAbove 1)
  have g₂ := hqin (a.succAbove 2)
  split_ifs at h ⊢ with c₂ c₀ d₂ d₀ <;> first
    | (exfalso; omega)
    | linarith [(b p (a.succAbove 0)).1, (b p (a.succAbove 0)).2, (b p (a.succAbove 1)).1,
        (b p (a.succAbove 1)).2, (b p (a.succAbove 2)).1, (b p (a.succAbove 2)).2,
        (b q (a.succAbove 0)).1, (b q (a.succAbove 0)).2, (b q (a.succAbove 1)).1,
        (b q (a.succAbove 1)).2, (b q (a.succAbove 2)).1, (b q (a.succAbove 2)).2]
    | exact edgePos_le hT t (Fin.succAbove_right_injective.ne (by decide : (1 : Fin 3) ≠ 0))
        (onEdge p hp 1 0 2 (by decide) (by decide) (by decide) (by omega))
        (onEdge q hq 1 0 2 (by decide) (by decide) (by decide) (by omega)) (by omega)
    | exact add_le_add_right (edgePos_le hT t
        (Fin.succAbove_right_injective.ne (by decide : (2 : Fin 3) ≠ 1))
        (onEdge p hp 2 1 0 (by decide) (by decide) (by decide) (by omega))
        (onEdge q hq 2 1 0 (by decide) (by decide) (by decide) (by omega)) (by omega)) _
    | exact add_le_add_right (edgePos_le hT t
        (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 2))
        (onEdge p hp 0 2 1 (by decide) (by decide) (by decide) (by omega))
        (onEdge q hq 0 2 1 (by decide) (by decide) (by decide) (by omega)) (by omega)) _

omit [DecidableEq K.secondSubdivision.Vertices] [Fintype K.secondSubdivision.Vertices] hT in
/-- Two chords not on one side of each other have ends in one of eight orders. -/
theorem orders_of_not_sameSide {p q r s : ℕ} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (h : ¬SameSide p q r s) :
    (p < r ∧ r < q ∧ q < s) ∨ (p < s ∧ s < q ∧ q < r) ∨ (q < r ∧ r < p ∧ p < s) ∨
      (q < s ∧ s < p ∧ p < r) ∨ (r < p ∧ p < s ∧ s < q) ∨ (r < q ∧ q < s ∧ s < p) ∨
      (s < p ∧ p < r ∧ r < q) ∨ (s < q ∧ q < r ∧ r < p) := by
  unfold SameSide at h
  rcases lt_or_gt_of_ne hpr with a | a <;> rcases lt_or_gt_of_ne hps with b | b <;>
    rcases lt_or_gt_of_ne hqr with c | c <;> rcases lt_or_gt_of_ne hqs with d | d <;>
    simp [a, b, c, d, a.not_gt, b.not_gt, c.not_gt, d.not_gt] at h ⊢

/-- Walks in a face between alternate inner points of the rim meet. -/
private theorem exists_mem_support_of_key_lt {t : σ} {a : Fin 4} {G : SimpleGraph (Fin 4 → ℝ)}
    (hG : ∀ y z, G.Adj y z → IsLiftedEdge K T t y z ∧ BothOnFace a y z)
    {x₁ x₂ x₃ x₄ : Point (2 * M)} (h₁ : x₁.OnFace a ∧ ∀ c, x₁.1 c ≠ 2 * M + 1)
    (h₂ : x₂.OnFace a ∧ ∀ c, x₂.1 c ≠ 2 * M + 1) (h₃ : x₃.OnFace a ∧ ∀ c, x₃.1 c ≠ 2 * M + 1)
    (h₄ : x₄.OnFace a ∧ ∀ c, x₄.1 c ≠ 2 * M + 1) (k₁ : x₁.key a < x₂.key a)
    (k₂ : x₂.key a < x₃.key a) (k₃ : x₃.key a < x₄.key a)
    (n₁ : edgePos K T hfin M t x₁ ≠ edgePos K T hfin M t x₂)
    (n₂ : edgePos K T hfin M t x₂ ≠ edgePos K T hfin M t x₃)
    (n₃ : edgePos K T hfin M t x₃ ≠ edgePos K T hfin M t x₄)
    (A : G.Walk (edgePos K T hfin M t x₁) (edgePos K T hfin M t x₃))
    (B : G.Walk (edgePos K T hfin M t x₂) (edgePos K T hfin M t x₄)) :
    ∃ y, y ∈ A.support ∧ y ∈ B.support := by
  classical
  revert A B n₁ n₂ n₃
  set pos := edgePos K T hfin M t with hpos
  intro n₁ n₂ n₃ A B
  -- equal parameters mean equal lifts
  have inj : ∀ {x x' : Point (2 * M)}, x.OnFace a → (∀ c, x.1 c ≠ 2 * M + 1) → x'.OnFace a →
      (∀ c, x'.1 c ≠ 2 * M + 1) → rimParam a (pos x) = rimParam a (pos x') → pos x = pos x' := by
    intro x x' hx hxi hx' hxi' e
    have e₁ := (rimParam_spec (hfin := hfin) hT t hx hxi).1
    have e₂ := (rimParam_spec (hfin := hfin) hT t hx' hxi').1
    rw [← hpos] at e₁ e₂
    funext c
    rcases eq_or_ne c a with rfl | hc
    · rw [hpos, ((edgePos_mem hT t x).2 _).2 hx, ((edgePos_mem hT t x').2 _).2 hx']
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
      rw [← congrFun e₁ i, ← congrFun e₂ i, e]
  let coords : (Fin 4 → ℝ) → Fin 3 → ℝ := fun y =>
    if y ∈ stdSimplex ℝ (Fin 4) ∧ y a = 0 then fun i => y (a.succAbove i) else Pi.single 0 1
  have hmem : ∀ y, coords y ∈ stdSimplex ℝ (Fin 3) := fun y => by
    simp only [coords]
    split_ifs with h
    · refine ⟨fun i => h.1.1 _, ?_⟩
      have := h.1.2
      rw [Fin.sum_univ_succAbove _ a, h.2, zero_add] at this
      exact this
    · exact single_mem_stdSimplex ℝ 0
  have hcoords : ∀ {x : Point (2 * M)}, x.OnFace a → (∀ c, x.1 c ≠ 2 * M + 1) →
      coords (pos x) = rimPoint (rimParam a (pos x)) := fun {x} hx hxi => by
    simp only [coords]
    rw [if_pos (show pos x ∈ stdSimplex ℝ (Fin 4) ∧ pos x a = 0 from
      ⟨(edgePos_mem hT t x).1.1, ((edgePos_mem hT t x).2 a).2 hx⟩)]
    exact (rimParam_spec hT t hx hxi).1.symm
  have hlt : ∀ {x x' : Point (2 * M)}, (x.OnFace a ∧ ∀ c, x.1 c ≠ 2 * M + 1) →
      (x'.OnFace a ∧ ∀ c, x'.1 c ≠ 2 * M + 1) → x.key a < x'.key a → pos x ≠ pos x' →
      rimParam a (pos x) < rimParam a (pos x') := fun hx hx' hk hne =>
    (rimParam_le hT t hx.1 hx'.1 hx.2 hx'.2 hk.le).lt_of_ne
      fun e => hne (inj hx.1 hx.2 hx'.1 hx'.2 e)
  refine exists_mem_support_of_alternate (pos := coords) hmem (fun u v u' v' huv huv' hd => ?_)
    (ta := rimParam a (pos x₁)) (tb := rimParam a (pos x₂)) (tc := rimParam a (pos x₃))
    (td := rimParam a (pos x₄)) ?_ (hlt h₁ h₂ k₁ n₁) (hlt h₂ h₃ k₂ n₂) (hlt h₃ h₄ k₃ n₃)
    (hcoords h₁.1 h₁.2) (hcoords h₂.1 h₂.2) (hcoords h₃.1 h₃.2) (hcoords h₄.1 h₄.2) A B
  · obtain ⟨hu, hu₀, hv₀⟩ := hG u v huv
    obtain ⟨hu', hu₀', hv₀'⟩ := hG u' v' huv'
    obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.1 hd
    simp only [coords] at hz hz'
    rw [if_pos ⟨hu.mem_stdSimplex, hu₀⟩, if_pos ⟨hu.symm.mem_stdSimplex, hv₀⟩,
      segment_eq_image_lineMap] at hz
    rw [if_pos ⟨hu'.mem_stdSimplex, hu₀'⟩, if_pos ⟨hu'.symm.mem_stdSimplex, hv₀'⟩,
      segment_eq_image_lineMap] at hz'
    obtain ⟨ρ₁, hρ₁, rfl⟩ := hz
    obtain ⟨ρ₂, hρ₂, e⟩ := hz'
    refine hu.meet hu' (u := AffineMap.lineMap u v ρ₁) ?_ ?_ <;> rw [segment_eq_image_lineMap]
    · exact mem_image_of_mem _ hρ₁
    · refine ⟨ρ₂, hρ₂, funext fun c => ?_⟩
      rcases eq_or_ne c a with rfl | hc
      · simp [AffineMap.lineMap_apply_module, hu₀, hv₀, hu₀', hv₀']
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
        simpa [AffineMap.lineMap_apply_module] using congrFun e i
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨(rimParam_spec hT t h₁.1 h₁.2).2, (rimParam_spec hT t h₂.1 h₂.2).2,
      (rimParam_spec hT t h₃.1 h₃.2).2, (rimParam_spec hT t h₄.1 h₄.2).2⟩

/-- Walks in a face with alternating ends meet. -/
theorem exists_mem_support_of_lifted (f : σ × Fin 4) (p q r s : Point (2 * M))
    (G : SimpleGraph (Fin 4 → ℝ))
    (hG : ∀ y z, G.Adj y z → IsLiftedEdge K T f.1 y z ∧ BothOnFace f.2 y z)
    (hmem : ∀ x ∈ ({p, q, r, s} : Set (Point (2 * M))),
      x.OnFace f.2 ∧ ∀ c, x.1 c ≠ 2 * M + 1)
    (hside : ¬SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2))
    (P : G.Walk (edgePos K T hfin M f.1 p) (edgePos K T hfin M f.1 q))
    (R : G.Walk (edgePos K T hfin M f.1 r) (edgePos K T hfin M f.1 s)) :
    ∃ y, y ∈ P.support ∧ y ∈ R.support := by
  classical
  obtain ⟨t, a⟩ := f
  simp only at hG hmem hside P R ⊢
  revert P R
  set pos := edgePos K T hfin M t with hpos
  intro P R
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hmem
  obtain ⟨hp, hq, hr, hs⟩ := hmem
  by_cases hcom : pos p = pos r ∨ pos p = pos s ∨ pos q = pos r ∨ pos q = pos s
  · rcases hcom with e | e | e | e
    · exact ⟨pos r, by rw [← e]; exact P.start_mem_support, R.start_mem_support⟩
    · exact ⟨pos s, by rw [← e]; exact P.start_mem_support, R.end_mem_support⟩
    · exact ⟨pos r, by rw [← e]; exact P.end_mem_support, R.start_mem_support⟩
    · exact ⟨pos s, by rw [← e]; exact P.end_mem_support, R.end_mem_support⟩
  push Not at hcom
  obtain ⟨npr, nps, nqr, nqs⟩ := hcom
  have core : ∀ {x₁ x₂ x₃ x₄ : Point (2 * M)},
      (x₁.OnFace a ∧ ∀ c, x₁.1 c ≠ 2 * M + 1) → (x₂.OnFace a ∧ ∀ c, x₂.1 c ≠ 2 * M + 1) →
      (x₃.OnFace a ∧ ∀ c, x₃.1 c ≠ 2 * M + 1) → (x₄.OnFace a ∧ ∀ c, x₄.1 c ≠ 2 * M + 1) →
      x₁.key a < x₂.key a → x₂.key a < x₃.key a → x₃.key a < x₄.key a →
      pos x₁ ≠ pos x₂ → pos x₂ ≠ pos x₃ → pos x₃ ≠ pos x₄ →
      ∀ (A : G.Walk (pos x₁) (pos x₃)) (B : G.Walk (pos x₂) (pos x₄)),
        ∃ y, y ∈ A.support ∧ y ∈ B.support :=
    fun h₁ h₂ h₃ h₄ k₁ k₂ k₃ n₁ n₂ n₃ A B =>
      exists_mem_support_of_key_lt hT hG h₁ h₂ h₃ h₄ k₁ k₂ k₃ n₁ n₂ n₃ A B
  have kne : ∀ {x x' : Point (2 * M)}, x.OnFace a → x'.OnFace a → pos x ≠ pos x' →
      x.key a ≠ x'.key a :=
    fun hx hx' hne e => hne (congrArg pos (Point.key_injective hx hx' e))
  have kpr := kne hp.1 hr.1 npr; have kps := kne hp.1 hs.1 nps
  have kqr := kne hq.1 hr.1 nqr; have kqs := kne hq.1 hs.1 nqs
  have orders := orders_of_not_sameSide kpr kps kqr kqs hside
  rcases orders with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ |
    ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩
  · exact core hp hr hq hs a₁ a₂ a₃ npr nqr.symm nqs P R
  · simpa using core hp hs hq hr a₁ a₂ a₃ nps nqs.symm nqr P R.reverse
  · simpa using core hq hr hp hs a₁ a₂ a₃ nqr npr.symm nps P.reverse R
  · simpa using core hq hs hp hr a₁ a₂ a₃ nqs nps.symm npr P.reverse R.reverse
  · simpa [and_comm] using core hr hp hs hq a₁ a₂ a₃ npr.symm nps nqs.symm R P
  · simpa [and_comm] using core hr hq hs hp a₁ a₂ a₃ nqr.symm nqs nps.symm R P.reverse
  · simpa [and_comm] using core hs hp hr hq a₁ a₂ a₃ nps.symm npr nqr.symm R.reverse P
  · simpa [and_comm] using core hs hq hr hp a₁ a₂ a₃ nqs.symm nqr npr.symm R.reverse P.reverse

end Rim

end NormalSurfaces
