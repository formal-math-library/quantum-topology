import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CohomologyShift
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimCells
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.Basic

/-!
# Homotopy colimits with radial cells are well-pointed

If on every cell there is a radius, equal to one exactly on the boundary and at the base point,
and a stretching away from the centre, the homotopy colimit over a finite poset has an open
neighbourhood of its base point that deforms to it within itself. It is built cell by cell: on a
cell it consists of the outer half over the part of the boundary already in it.
-/

noncomputable section

namespace Canon.LinkHomology.HomotopyCoherentDiagram

open Set Topology
open scoped unitInterval

variable {P : Type} [PartialOrder P] {D : HomotopyCoherentDiagram P}

/-- Radii and stretchings on the cells of the homotopy colimit. -/
structure RadialCells (D : HomotopyCoherentDiagram P) where
  /-- The radius. -/
  radius : ∀ C : ChainBelow P, C((Fin C.length → I) × D.space C.top, ℝ)
  /-- The stretching by a factor. -/
  stretch : ∀ C : ChainBelow P,
    C(ℝ × ((Fin C.length → I) × D.space C.top), (Fin C.length → I) × D.space C.top)
  isClosed_base : ∀ x, IsClosed ({D.base x} : Set (D.space x))
  radius_nonneg : ∀ C z, 0 ≤ radius C z
  radius_le_one : ∀ C z, radius C z ≤ 1
  radius_eq_one_iff : ∀ C z, radius C z = 1 ↔ z ∈ D.cellBoundary C {D.base C.top}
  stretch_one : ∀ C z, stretch C (1, z) = z
  radius_stretch : ∀ C z (s : ℝ), 1 ≤ s → s * radius C z ≤ 1 →
    radius C (stretch C (s, z)) = s * radius C z
  stretch_stretch : ∀ C z (s s' : ℝ), 1 ≤ s → 1 ≤ s' → s * radius C z ≤ 1 →
    stretch C (s', stretch C (s, z)) = stretch C (s' * s, z)

/-- The values on cells: the deformation, with membership in the neighbourhood along it, and
being different from the base point. -/
abbrev PointedValue (D : HomotopyCoherentDiagram P) : Type :=
  C(ℝ, D.Hocolim × Prop) × Prop

/-- The value at the base point. -/
def baseValue (D : HomotopyCoherentDiagram P) : PointedValue D :=
  (ContinuousMap.const ℝ (Hocolim.basePoint D, True), False)

/-- The time by which the cells of chains of length `m` have finished moving. -/
def finishTime (m : ℕ) : ℝ := 2 ^ (m + 1) - 1

theorem two_mul_finishTime_add_one_le {m M : ℕ} (h : m < M) :
    2 * finishTime m + 1 ≤ finishTime M := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show m + 2 ≤ M + 1 by omega)
  simp only [finishTime, pow_succ] at this ⊢
  linarith

theorem one_le_finishTime (m : ℕ) : 1 ≤ finishTime m := by
  have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)
  simp only [finishTime, pow_succ]
  linarith

/-- What the values on a cell satisfy. -/
structure IsContracting (Φ : CellFun D (PointedValue D)) (C : ChainBelow P)
    (f : C((Fin C.length → I) × D.space C.top, PointedValue D)) : Prop where
  start : ∀ z, ((f z).1 0).1 = D.cellClass C z
  before : ∀ z (τ : ℝ), τ ≤ 0 → (f z).1 τ = (f z).1 0
  base : ∀ t, f (t, D.base C.top) = baseValue D
  inside : ∀ z, ((f z).1 0).2 → ∀ τ, ((f z).1 τ).2
  finish : ∀ z, ((f z).1 0).2 → ∀ τ, finishTime C.length ≤ τ →
    ((f z).1 τ).1 = Hocolim.basePoint D
  tracked : ∀ z τ, (∃ z', D.cellClass C z' = ((f z).1 τ).1 ∧ (((f z').1 0).2 ↔ ((f z).1 τ).2)) ∨
    ∃ C' z', C'.length < C.length ∧ D.cellClass C' z' = ((f z).1 τ).1 ∧
      (((Φ C' z').1 0).2 ↔ ((f z).1 τ).2)
  separated : ∀ z, ¬ (f z).2 → D.cellClass C z = Hocolim.basePoint D

theorem IsContracting.congr {Φ Φ' : CellFun D (PointedValue D)} {C : ChainBelow P}
    {f : C((Fin C.length → I) × D.space C.top, PointedValue D)}
    (h : ∀ C', C'.length < C.length → Φ' C' = Φ C') (hf : IsContracting Φ C f) :
    IsContracting Φ' C f :=
  ⟨hf.start, hf.before, hf.base, hf.inside, hf.finish, fun z τ => (hf.tracked z τ).imp_right
    fun ⟨C', z', hlen, h1, h2⟩ => ⟨C', z', hlen, h1, by rwa [h C' hlen]⟩, hf.separated⟩

variable {Φ : CellFun D (PointedValue D)}

/-- The values on a cell of the next length. -/
theorem RadialCells.exists_contracting (R : RadialCells D) (C : ChainBelow P)
    (hΦ : IsGluedBelow Φ C.length)
    (hlow : ∀ C', C'.length < C.length → IsContracting Φ C' (Φ C')) :
    ∃ f : C((Fin C.length → I) × D.space C.top, PointedValue D),
      (∀ i e z, z.1 i = (if e then 1 else 0) → f z = face Φ C.top C.length C.2.2 i e z) ∧
        IsContracting Φ C f := by
  classical
  obtain ⟨g, hgA, hgF⟩ := hΦ.exists_boundary C rfl (R.isClosed_base C.top)
    (.const _ (baseValue D)) fun i e z h hy => by
      obtain ⟨x, N, c, h₁, h₂⟩ := C
      obtain ⟨t, y⟩ := z
      obtain rfl : y = D.base x := hy
      change Fin N at i
      cases e
      · show Φ (ChainBelow.drop ⟨x, N, c, h₁, h₂⟩ i) (_, D.map _ (_, D.base x)) = baseValue D
        refine Eq.trans (congrArg (fun y => Φ (ChainBelow.drop ⟨x, N, c, h₁, h₂⟩ i) (_, y))
          (D.map_base _ _)) ?_
        exact (hlow (ChainBelow.drop ⟨x, N, c, h₁, h₂⟩ i)
          (Nat.sub_lt i.pos (Nat.succ_pos _))).base _
      · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel i.pos).symm⟩
        exact (face_true x c h₁ h₂ i (t, D.base x)).trans
          ((hlow (ChainBelow.removeNth c h₁ h₂ i) (Nat.lt_succ_self m)).base _)
  let X := (Fin C.length → I) × D.space C.top
  let K : Set X := D.cellBoundary C {D.base C.top}
  let ρ := R.radius C
  let str := R.stretch C
  have hK : ∀ w : K, ((g w).1 0).1 = D.cellClass C w.1 ∧
      (∀ τ, τ ≤ 0 → (g w).1 τ = (g w).1 0) ∧ (((g w).1 0).2 → ∀ τ, ((g w).1 τ).2) ∧
      (((g w).1 0).2 → ∀ τ, finishTime C.length ≤ 2 * τ + 1 →
        ((g w).1 τ).1 = Hocolim.basePoint D) ∧
      (∀ τ, (∃ w' : K, D.cellClass C w'.1 = ((g w).1 τ).1 ∧
          (((g w').1 0).2 ↔ ((g w).1 τ).2)) ∨
        ∃ C' z', C'.length < C.length ∧ D.cellClass C' z' = ((g w).1 τ).1 ∧
          (((Φ C' z').1 0).2 ↔ ((g w).1 τ).2)) ∧
      (¬ (g w).2 → D.cellClass C w.1 = Hocolim.basePoint D) := by
    rintro ⟨z, ⟨i, h⟩ | hy⟩
    · obtain ⟨e, he⟩ : ∃ e : Bool, z.1 i = if e then 1 else 0 :=
        h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
      obtain ⟨C', z', hlen, hval, hcls⟩ := exists_face_eq Φ C i e he
      rw [hgF i e _ he, hval, hcls]
      have hq := hlow C' hlen
      refine ⟨hq.start z', hq.before z', hq.inside z', fun h0 τ hτ => hq.finish z' h0 τ ?_,
        fun τ => Or.inr ?_, hq.separated z'⟩
      · linarith [two_mul_finishTime_add_one_le hlen]
      · rcases hq.tracked z' τ with ⟨z'', h1, h2⟩ | ⟨C'', z'', hlt, h1, h2⟩
        · exact ⟨C', z'', hlen, h1, h2⟩
        · exact ⟨C'', z'', hlt.trans hlen, h1, h2⟩
    · have hw : g ⟨z, .inr hy⟩ = baseValue D := hgA _ hy
      obtain ⟨t, y⟩ := z
      obtain rfl : y = D.base C.top := hy
      rw [hw]
      exact ⟨(D.cellClass_base C t).symm, fun _ _ => rfl, fun _ _ => trivial, fun _ _ _ => rfl,
        fun _ => .inl ⟨⟨(t, D.base C.top), .inr (Set.mem_singleton _)⟩, D.cellClass_base C t,
          by rw [hw]; exact Iff.rfl⟩,
        fun _ => D.cellClass_base C t⟩
  let U : Set X := {z | 0 < ρ z}
  have hU : IsOpen U := isOpen_lt continuous_const ρ.continuous
  have hinv : ∀ z ∈ U, 1 ≤ (ρ z)⁻¹ := fun z hz =>
    (one_le_inv₀ hz).2 (R.radius_le_one C z)
  let π : U → K := fun z => ⟨str ((ρ z.1)⁻¹, z.1), (R.radius_eq_one_iff C _).1 (by
    rw [R.radius_stretch C _ _ (hinv z.1 z.2) (le_of_eq (inv_mul_cancel₀ z.2.ne')),
      inv_mul_cancel₀ z.2.ne'])⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk
        (str.continuous.comp (Continuous.prodMk ?_ continuous_subtype_val)) _
    exact (ρ.continuous.comp continuous_subtype_val).inv₀ fun z => z.2.ne'
  have hπK : ∀ w : K, ∃ h : w.1 ∈ U, π ⟨w.1, h⟩ = w := fun w => by
    have h1 : ρ w.1 = 1 := (R.radius_eq_one_iff C _).2 w.2
    refine ⟨show 0 < ρ w.1 by rw [h1]; exact one_pos, Subtype.ext ?_⟩
    show str ((ρ w.1)⁻¹, w.1) = w.1
    rw [h1, inv_one]
    exact R.stretch_one C _
  -- membership in the neighbourhood, and being different from the base point
  let inW : X → Prop := fun z => ∃ h : z ∈ U, 1 / 2 < ρ z ∧ ((g (π ⟨z, h⟩)).1 0).2
  have hev : Continuous fun w : K => ((g w).1 0).2 :=
    continuous_snd.comp ((continuous_eval_const 0).comp (continuous_fst.comp g.continuous))
  have hinW : Continuous inW := continuous_Prop.2 (by
    have h1 : IsOpen ({z : U | 1 / 2 < ρ z.1} ∩ {z : U | ((g (π z)).1 0).2}) :=
      (isOpen_lt continuous_const (ρ.continuous.comp continuous_subtype_val)).inter
        (continuous_Prop.1 (hev.comp hπc))
    convert hU.isOpenMap_subtype_val _ h1 using 1
    ext z
    exact ⟨fun ⟨h, h'⟩ => ⟨⟨z, h⟩, h', rfl⟩, fun ⟨⟨_, h⟩, h', e⟩ => e ▸ ⟨h, h'⟩⟩)
  let away : X → Prop := fun z => ρ z < 1 ∨ ∃ h : z ∈ U, (g (π ⟨z, h⟩)).2
  have haway : Continuous away := continuous_Prop.2 (by
    have h1 : IsOpen {z : U | (g (π z)).2} :=
      continuous_Prop.1 (continuous_snd.comp (g.continuous.comp hπc))
    convert (isOpen_lt ρ.continuous continuous_const).union (hU.isOpenMap_subtype_val _ h1) using 1
    ext z
    exact or_congr Iff.rfl
      ⟨fun ⟨h, h'⟩ => ⟨⟨z, h⟩, h', rfl⟩, fun ⟨⟨_, h⟩, h', e⟩ => e ▸ ⟨h, h'⟩⟩)
  -- stretch, then do as the boundary point reached does
  let s : ℝ → ℝ := fun τ => 1 + max τ 0
  have hs : ∀ τ, 1 ≤ s τ := fun τ => le_add_of_nonneg_right (le_max_right _ _)
  have hpos : ∀ z τ, 1 ≤ s τ * ρ z → z ∈ U := fun z τ h => by
    rcases (R.radius_nonneg C z).lt_or_eq with h' | h'
    · exact h'
    · exact absurd h (by rw [show ρ z = 0 from h'.symm]; simp)
  let F : X × ℝ → D.Hocolim × Prop := fun p =>
    if h : s p.2 * ρ p.1 ≤ 1 then (D.cellClass C (str (s p.2, p.1)), inW (str (s p.2, p.1)))
    else (g (π ⟨p.1, hpos p.1 p.2 (le_of_not_ge h)⟩)).1 (s p.2 * ρ p.1 - 1)
  have hπstr : ∀ z τ (h : z ∈ U), s τ * ρ z ≤ 1 → ∃ h' : str (s τ, z) ∈ U,
      π ⟨str (s τ, z), h'⟩ = π ⟨z, h⟩ := fun z τ h hle => by
    have hr : ρ (str (s τ, z)) = s τ * ρ z := R.radius_stretch C z _ (hs τ) hle
    have hp : 0 < s τ * ρ z := mul_pos (by linarith [hs τ]) h
    refine ⟨show 0 < ρ (str (s τ, z)) by rwa [hr], Subtype.ext ?_⟩
    show str ((ρ (str (s τ, z)))⁻¹, str (s τ, z)) = str ((ρ z)⁻¹, z)
    rw [hr, R.stretch_stretch C z _ _ (hs τ) ((one_le_inv₀ hp).2 hle) hle, mul_inv, mul_comm
        (s τ)⁻¹,
      mul_assoc, inv_mul_cancel₀ (by linarith [hs τ]), mul_one]
  have hedge : ∀ z τ (h : z ∈ U), s τ * ρ z = 1 →
      (D.cellClass C (str (s τ, z)), inW (str (s τ, z))) = (g (π ⟨z, h⟩)).1 0 := fun z τ h he => by
    have hr : ρ (str (s τ, z)) = 1 := (R.radius_stretch C z _ (hs τ) he.le).trans he
    obtain ⟨hU', hπ'⟩ := hπstr z τ h he.le
    have he' : str (s τ, z) = (π ⟨z, h⟩).1 := by
      show _ = str ((ρ z)⁻¹, z)
      rw [eq_inv_of_mul_eq_one_left he]
    refine Prod.ext (((hK _).1.trans (congrArg _ he'.symm)).symm) (propext ?_)
    exact ⟨fun ⟨h', _, h''⟩ => hπ' ▸ h'', fun h' => ⟨hU', by rw [hr]; norm_num, hπ'.symm ▸ h'⟩⟩
  have hFc : Continuous F := by
    have hsc : Continuous fun p : X × ℝ => s p.2 * ρ p.1 :=
      (continuous_const.add (continuous_snd.max continuous_const)).mul
        (ρ.continuous.comp continuous_fst)
    rw [← continuousOn_univ, ← show {p : X × ℝ | s p.2 * ρ p.1 ≤ 1} ∪ {p | 1 ≤ s p.2 * ρ p.1} =
      univ from eq_univ_of_forall fun p => le_total (s p.2 * ρ p.1) 1]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hsc continuous_const)
      (isClosed_le continuous_const hsc)
    · have hstr : Continuous fun p : X × ℝ => str (s p.2, p.1) := str.continuous.comp
        ((continuous_const.add (continuous_snd.max continuous_const)).prodMk continuous_fst)
      exact (((D.cellClass C).continuous.comp hstr).prodMk (hinW.comp hstr)).continuousOn.congr
        fun p hp => dif_pos hp
    · rw [continuousOn_iff_continuous_domRestrict]
      let S : Set (X × ℝ) := {p | 1 ≤ s p.2 * ρ p.1}
      have h2 : Continuous fun p : S =>
          (g (π ⟨p.1.1, hpos _ _ p.2⟩)).1 (s p.1.2 * ρ p.1.1 - 1) :=
        ((continuous_fst.comp g.continuous).comp (hπc.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).eval
          ((hsc.comp continuous_subtype_val).sub continuous_const)
      refine h2.congr fun p => ?_
      show _ = F p.1
      by_cases h : s p.1.2 * ρ p.1.1 ≤ 1
      · rw [show F p.1 = _ from dif_pos h, le_antisymm h p.2, sub_self]
        exact (hedge _ _ _ (le_antisymm h p.2)).symm
      · exact (show F p.1 = _ from dif_neg h).symm
  let f : C(X, PointedValue D) := ⟨fun z => ((ContinuousMap.curry ⟨F, hFc⟩) z, away z),
    (ContinuousMap.curry ⟨F, hFc⟩).continuous.prodMk haway⟩
  have hs0 : s 0 = 1 := by simp [s]
  have hzero : ∀ z, (f z).1 0 = (D.cellClass C z, inW z) := fun z => by
    show F (z, 0) = _
    rw [show F (z, 0) = _ from dif_pos (by rw [hs0, one_mul]; exact R.radius_le_one C z), hs0,
      R.stretch_one]
  have hfix : ∀ w : K, f w.1 = g w := fun w => by
    obtain ⟨hU', hπw⟩ := hπK w
    have h1 : ρ w.1 = 1 := (R.radius_eq_one_iff C _).2 w.2
    refine Prod.ext (ContinuousMap.ext fun τ => ?_) (propext ?_)
    · show F (w.1, τ) = _
      by_cases h : s τ * ρ w.1 ≤ 1
      · have hτ : τ ≤ 0 := by
          rw [h1, mul_one] at h
          linarith [le_max_left τ 0, h]
        rw [show F (w.1, τ) = _ from dif_pos h,
          hedge w.1 τ hU' (le_antisymm h (by rw [h1, mul_one]; exact hs τ)), hπw, (hK w).2.1 τ hτ]
      · have hτ : 0 ≤ τ := by
          by_contra hτ
          exact h (by rw [h1, mul_one]; simp [s, max_eq_right (not_le.1 hτ).le])
        rw [show F (w.1, τ) = _ from dif_neg h, hπw, h1, mul_one]
        simp [s, max_eq_left hτ]
    · refine ⟨fun h => h.elim (fun h => absurd h1 h.ne) fun ⟨_, h⟩ => hπw ▸ h, fun h => ?_⟩
      exact .inr ⟨hU', hπw.symm ▸ h⟩
  refine ⟨f, fun i e z h => (hfix ⟨z, mem_cellBoundary_face h⟩).trans (hgF i e ⟨z, _⟩ h), ?_⟩
  refine ⟨fun z => congrArg Prod.fst (hzero z), fun z τ hτ => ?_, fun t => ?_, fun z h0 τ => ?_,
    fun z h0 τ hτ => ?_, fun z τ => ?_, fun z h => ?_⟩
  · show F (z, τ) = F (z, 0)
    have he : s τ = s 0 := by simp [s, max_eq_right hτ]
    simp only [F, he]
  · exact (hfix ⟨(t, D.base C.top), .inr (Set.mem_singleton _)⟩).trans (hgA _ (Set.mem_singleton _))
  · rw [hzero] at h0
    obtain ⟨hzU, hhalf, hg0⟩ := h0
    show (F (z, τ)).2
    by_cases h : s τ * ρ z ≤ 1
    · rw [show F (z, τ) = _ from dif_pos h]
      obtain ⟨hU', hπ'⟩ := hπstr z τ hzU h
      refine ⟨hU', ?_, hπ'.symm ▸ hg0⟩
      rw [R.radius_stretch C z _ (hs τ) h]
      nlinarith [hs τ, R.radius_nonneg C z]
    · rw [show F (z, τ) = _ from dif_neg h]
      exact (hK _).2.2.1 hg0 _
  · rw [hzero] at h0
    obtain ⟨hzU, hhalf, hg0⟩ := h0
    show (F (z, τ)).1 = _
    have hτ1 : 1 ≤ τ := (one_le_finishTime _).trans hτ
    have hsτ : s τ = 1 + τ := by simp [s, max_eq_left (by linarith : (0 : ℝ) ≤ τ)]
    have h : ¬ s τ * ρ z ≤ 1 := by rw [hsτ]; nlinarith
    rw [show F (z, τ) = _ from dif_neg h]
    exact (hK _).2.2.2.1 hg0 _ (by rw [hsτ]; nlinarith)
  · rw [show (f z).1 τ = F (z, τ) from rfl]
    by_cases h : s τ * ρ z ≤ 1
    · rw [show F (z, τ) = _ from dif_pos h]
      exact .inl ⟨str (s τ, z), rfl, Iff.of_eq (congrArg Prod.snd (hzero _))⟩
    · rw [show F (z, τ) = _ from dif_neg h]
      rcases (hK (π ⟨z, hpos z τ (le_of_not_ge h)⟩)).2.2.2.2.1 (s τ * ρ z - 1) with
        ⟨w, h1, h2⟩ | ⟨C', z', hlen, h1, h2⟩
      · exact .inl ⟨w.1, h1, by rw [hfix w]; exact h2⟩
      · exact .inr ⟨C', z', hlen, h1, h2⟩
  · change ¬ away z at h
    have h1 : ρ z = 1 := le_antisymm (R.radius_le_one C z) (not_lt.1 fun h' => h (.inl h'))
    obtain ⟨hU', hπw⟩ := hπK ⟨z, (R.radius_eq_one_iff C z).1 h1⟩
    exact (hK ⟨z, (R.radius_eq_one_iff C z).1 h1⟩).2.2.2.2.2
      fun h' => h (.inr ⟨hU', hπw.symm ▸ h'⟩)

/-- The homotopy colimit over a finite poset of a diagram with radial cells has an open
neighbourhood of its base point deforming to it within itself, and its base point is closed. -/
theorem RadialCells.isWellPointed [Finite P] (R : RadialCells D) :
    ModTwoCochain.IsWellPointed D.Hocolim (Hocolim.basePoint D) := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨Φ, hglue, hΦ⟩ := exists_glued (fun Φ C f => IsContracting Φ C f)
    (fun _ _ _ _ h hf => hf.congr h) (fun _ C hΨ hlow => R.exists_contracting C hΨ hlow)
    (baseValue D)
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_lift hglue (baseValue D) fun C t => (hΦ C).base t
  have hlen : ∀ C : ChainBelow P, C.length ≤ Fintype.card P := fun C => by
    refine (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective C.vertices ?_)
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (C.anti i j h').ne h.symm
    · exact (C.anti j i h').ne h
  let T := finishTime (Fintype.card P)
  let W : Set D.Hocolim := {x | ((ψ x).1 0).2}
  let H : C(D.Hocolim × ℝ, D.Hocolim) := ⟨fun p => ((ψ p.1).1 (T * p.2)).1,
    continuous_fst.comp (((continuous_fst.comp ψ.continuous).comp continuous_fst).eval
      (continuous_const.mul continuous_snd))⟩
  have hbase : ∀ τ, (ψ (Hocolim.basePoint D)).1 τ = (Hocolim.basePoint D, True) := fun τ => by
    rw [hψ₀]
    rfl
  refine ⟨?_, W, H, continuous_Prop.1 (continuous_snd.comp
    ((continuous_eval_const 0).comp (continuous_fst.comp ψ.continuous))), ?_, fun x => ?_,
    fun τ => congrArg Prod.fst (hbase _), ?_, fun x hx => ?_⟩
  · have hO : IsOpen {x | (ψ x).2} := continuous_Prop.1 (continuous_snd.comp ψ.continuous)
    convert hO.isClosed_compl using 1
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain rfl : x = Hocolim.basePoint D := hx
      show ¬ (ψ _).2
      rw [hψ₀]
      exact not_false
    · induction x using Quot.ind with
      | mk w =>
        rcases w with ⟨C, z⟩ | u
        · exact (hΦ C).separated z fun h => hx (by
            show (ψ (D.cellClass C z)).2
            rwa [hψ])
        · rfl
  · show ((ψ _).1 0).2
    rw [hbase]
    trivial
  · show ((ψ x).1 (T * 0)).1 = x
    rw [mul_zero]
    induction x using Quot.ind with
    | mk w =>
      rcases w with ⟨C, z⟩ | u
      · exact (congrArg (fun v : PointedValue D => (v.1 0).1) (hψ C z)).trans ((hΦ C).start z)
      · exact congrArg Prod.fst (hbase 0)
  · rintro ⟨x, τ⟩ ⟨hx, -⟩
    show ((ψ ((ψ x).1 (T * τ)).1).1 0).2
    induction x using Quot.ind with
    | mk w =>
      rcases w with ⟨C, z⟩ | u
      · change ((ψ (D.cellClass C z)).1 0).2 at hx
        show ((ψ ((ψ (D.cellClass C z)).1 (T * τ)).1).1 0).2
        rw [hψ] at hx ⊢
        have hin := (hΦ C).inside z hx (T * τ)
        rcases (hΦ C).tracked z (T * τ) with ⟨z', h1, h2⟩ | ⟨C', z', -, h1, h2⟩ <;>
        · rw [← h1, hψ]
          exact h2.2 hin
      · show ((ψ ((ψ (Hocolim.basePoint D)).1 (T * τ)).1).1 0).2
        rw [hbase, hbase]
        trivial
  · show ((ψ x).1 (T * 1)).1 = _
    rw [mul_one]
    induction x using Quot.ind with
    | mk w =>
      rcases w with ⟨C, z⟩ | u
      · change ((ψ (D.cellClass C z)).1 0).2 at hx
        show ((ψ (D.cellClass C z)).1 T).1 = _
        rw [hψ] at hx ⊢
        refine (hΦ C).finish z hx T ?_
        rcases (hlen C).lt_or_eq with h | h
        · linarith [two_mul_finishTime_add_one_le h, one_le_finishTime C.length]
        · rw [h]
      · exact congrArg Prod.fst (hbase _)

end Canon.LinkHomology.HomotopyCoherentDiagram

end
