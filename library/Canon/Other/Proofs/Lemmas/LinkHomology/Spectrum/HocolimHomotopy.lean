import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimMap
import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.ProjIcc

/-!
# Inclusions of diagrams that induce homotopy equivalences of homotopy colimits

Let `ι : D → E` be a strictly natural inclusion of homotopy coherent diagrams on a poset with a
retraction at each object. If for every cube of times the product with the space of `E` deforms
onto the boundary of the cube together with the image of `ι`, the homotopy colimit of `D` is a
based deformation retract of that of `E`. The cells of longer chains are pushed in first.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set Topology

namespace HomotopyCoherentDiagram

variable {P : Type} [PartialOrder P]

/-- A strictly natural based inclusion of diagrams with a retraction at each object, along which
every cell deforms onto its boundary together with the image. -/
structure DeformableInclusion (D E : HomotopyCoherentDiagram P) where
  /-- The inclusion at an object. -/
  incl : ∀ x, C(D.space x, E.space x)
  /-- The retraction at an object. -/
  retr : ∀ x, C(E.space x, D.space x)
  retr_incl : ∀ x p, retr x (incl x p) = p
  incl_base : ∀ x, incl x (D.base x) = E.base x
  natural : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y) (t : Fin m → I) p,
    E.map hc (t, incl x p) = incl y (D.map hc (t, p))
  isClosed_range : ∀ x, IsClosed (range (incl x))
  /-- The deformation of a cube of times times a space. -/
  push : ∀ x m, C(I × ((Fin m → I) × E.space x), (Fin m → I) × E.space x)
  push_zero : ∀ x m z, push x m (0, z) = z
  push_fix : ∀ x m (s : I) (z : (Fin m → I) × E.space x),
    ((∃ i, z.1 i = 0 ∨ z.1 i = 1) ∨ z.2 ∈ range (incl x)) → push x m (s, z) = z
  push_one : ∀ x m (z : (Fin m → I) × E.space x),
    (∃ i, (push x m (1, z)).1 i = 0 ∨ (push x m (1, z)).1 i = 1) ∨
      (push x m (1, z)).2 ∈ range (incl x)

namespace DeformableInclusion

variable {D E : HomotopyCoherentDiagram P} (ι : DeformableInclusion D E)

theorem incl_retr {x : P} {y : E.space x} (hy : y ∈ range (ι.incl x)) :
    ι.incl x (ι.retr x y) = y := by
  obtain ⟨p, rfl⟩ := hy
  rw [ι.retr_incl]

/-- The inclusion as a strictly natural map. -/
def toHom : Hom D E := ⟨ι.incl, ι.incl_base, ι.natural⟩

/-- The map of homotopy colimits induced by the inclusion. -/
def hocolimMap : C(D.Hocolim, E.Hocolim) := ι.toHom.hocolimMap

theorem hocolimMap_cellClass (C : ChainBelow P) (t : Fin C.length → I) (p : D.space C.top) :
    ι.hocolimMap (D.cellClass C (t, p)) = E.cellClass C (t, ι.incl _ p) := rfl

/-- The values at the cells of a chain of a deformation and of its final retraction. -/
abbrev CellValue (D E : HomotopyCoherentDiagram P) : Type :=
  C(I, E.Hocolim) × D.Hocolim

/-- The value that a point of the image has. -/
def keptValue (ι : DeformableInclusion D E) (C : ChainBelow P) (t : Fin C.length → I)
    (y : E.space C.top) : CellValue D E :=
  (.const I (E.cellClass C (t, y)), D.cellClass C (t, ι.retr _ y))

/-- The time at which the cells of chains of length `m` start to move. -/
def start (m : ℕ) : ℝ := (1 / 2) ^ (m + 1)

theorem start_pos (m : ℕ) : 0 < start m := by unfold start; positivity

theorem two_mul_start_le (m : ℕ) : 2 * start m ≤ 1 := by
  have := pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [start, pow_succ]
  linarith

theorem two_mul_start_le_start {m M : ℕ} (h : m < M) : 2 * start M ≤ start m := by
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  simp only [start, pow_succ] at this ⊢
  linarith

theorem continuous_keptValue (C : ChainBelow P) :
    Continuous fun z : (Fin C.length → I) × E.space C.top => ι.keptValue C z.1 z.2 :=
  (ContinuousMap.continuous_const'.comp (E.cellClass C).continuous).prodMk
    ((D.cellClass C).continuous.comp
      (continuous_fst.prodMk ((ι.retr _).continuous.comp continuous_snd)))

/-- What the values on a cell satisfy: they keep the image fixed, wait for their turn and end at
the retraction. -/
structure IsPush (C : ChainBelow P) (f : C((Fin C.length → I) × E.space C.top, CellValue D E)) :
    Prop where
  kept : ∀ z, z.2 ∈ range (ι.incl _) → f z = ι.keptValue C z.1 z.2
  wait : ∀ z (τ : I), (τ : ℝ) ≤ start C.length → (f z).1 τ = E.cellClass C z
  last : ∀ z, (f z).1 1 = ι.hocolimMap (f z).2

variable {ι} {Φ : CellFun E (CellValue D E)}

theorem face_kept (C : ChainBelow P)
    (hlow : ∀ C', C'.length < C.length → ι.IsPush C' (Φ C')) (i : Fin C.length) (e : Bool)
    (z : (Fin C.length → I) × E.space C.top) (hi : z.1 i = if e then 1 else 0)
    (hy : z.2 ∈ range (ι.incl _)) :
    face Φ C.top C.length C.2.2 i e z = ι.keptValue C z.1 z.2 := by
  obtain ⟨t, y⟩ := z
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨x, N, c, h₁, h₂⟩ := C
  change Fin N at i
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hi
  · refine ((hlow _ (Nat.sub_lt i.pos (Nat.succ_pos _))).kept (_, _)
      ⟨_, (ι.natural _ _ p).symm⟩).trans (Prod.ext (ContinuousMap.ext fun _ => ?_) ?_)
    · exact (Quot.sound (.inr (.inl ⟨⟨x, N, c, h₁, h₂⟩, i, t, ι.incl x p, hi, rfl, rfl⟩))).symm
    · show D.cellClass _ _ = D.cellClass _ _
      refine (congrArg (fun q => D.cellClass _ (_, q))
        ((congrArg (ι.retr _) (ι.natural _ _ p)).trans (ι.retr_incl _ _))).trans (Eq.trans ?_
        (congrArg (fun q => D.cellClass _ (_, q)) (ι.retr_incl _ p).symm))
      exact (Quot.sound (.inr (.inl ⟨⟨x, N, c, h₁, h₂⟩, i, t, p, hi, rfl, rfl⟩))).symm
  · obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel i.pos).symm⟩
    refine (face_true x c h₁ h₂ i (t, ι.incl x p)).trans (((hlow
      (ChainBelow.removeNth c h₁ h₂ i) (Nat.lt_succ_self N)).kept (_, _) ⟨p, rfl⟩).trans
      (Prod.ext (ContinuousMap.ext fun _ => ?_) ?_))
    · exact (Quot.sound (.inl ⟨x, N, c, h₁, h₂, i, t, ι.incl x p, hi, rfl, rfl⟩)).symm
    · show D.cellClass (ChainBelow.removeNth c h₁ h₂ i) (t ∘ i.succAbove, ι.retr x (ι.incl x p)) =
        D.cellClass ⟨x, N + 1, c, h₁, h₂⟩ (t, ι.retr x (ι.incl x p))
      rw [ι.retr_incl]
      exact (Quot.sound (.inl ⟨x, N, c, h₁, h₂, i, t, p, hi, rfl, rfl⟩)).symm

variable (ι) in
/-- The values on a cell of the next length: push the cell in during its own period, then do
as the boundary point reached does. -/
theorem exists_push (C : ChainBelow P) (hΦ : IsGluedBelow Φ C.length)
    (hlow : ∀ C', C'.length < C.length → ι.IsPush C' (Φ C')) :
    ∃ f : C((Fin C.length → I) × E.space C.top, CellValue D E),
      (∀ i e z, z.1 i = (if e then 1 else 0) → f z = face Φ C.top C.length C.2.2 i e z) ∧
        ι.IsPush C f := by
  classical
  obtain ⟨g, hgA, hgF⟩ := hΦ.exists_boundary C rfl (ι.isClosed_range C.top)
    ⟨_, ι.continuous_keptValue C⟩ fun i e z h hy => face_kept C hlow i e z h hy
  let X := (Fin C.length → I) × E.space C.top
  let K : Set X := E.cellBoundary C (range (ι.incl C.top))
  have hK : ∀ w : K, (g w).1 1 = ι.hocolimMap (g w).2 ∧
      ∀ τ : I, (τ : ℝ) ≤ 2 * start C.length → (g w).1 τ = E.cellClass C w.1 := by
    rintro ⟨z, ⟨i, h⟩ | hy⟩
    · obtain ⟨e, he⟩ : ∃ e : Bool, z.1 i = if e then 1 else 0 :=
        h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
      obtain ⟨C', z', hlen, hval, hcls⟩ := exists_face_eq Φ C i e he
      rw [hgF i e _ he, hval, hcls]
      exact ⟨(hlow C' hlen).last z', fun τ hτ =>
        (hlow C' hlen).wait z' τ (hτ.trans (two_mul_start_le_start hlen))⟩
    · rw [hgA _ hy]
      refine ⟨?_, fun τ _ => rfl⟩
      show E.cellClass C z = ι.hocolimMap (D.cellClass C (z.1, ι.retr _ z.2))
      rw [ι.hocolimMap_cellClass, ι.incl_retr hy]
  let proj : C(X, K) := ⟨fun z => ⟨ι.push _ _ (1, z), ι.push_one _ _ z⟩,
    ((ι.push _ _).continuous.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  let lam : I → I := fun τ => projIcc 0 1 zero_le_one ((τ : ℝ) / start C.length - 1)
  have hlam : Continuous lam :=
    continuous_projIcc.comp ((continuous_subtype_val.div_const _).sub continuous_const)
  have hsM := start_pos C.length
  have hfirst : Continuous fun p : X × I => E.cellClass C (ι.push _ _ (lam p.2, p.1)) :=
    (E.cellClass C).continuous.comp ((ι.push _ _).continuous.comp
      ((hlam.comp continuous_snd).prodMk continuous_fst))
  have hsecond : Continuous fun p : X × I => (g (proj p.1)).1 p.2 :=
    ((continuous_fst.comp (g.continuous.comp proj.continuous)).comp continuous_fst).eval
      continuous_snd
  have hjoin : Continuous fun p : X × I => if (p.2 : ℝ) ≤ 2 * start C.length
      then E.cellClass C (ι.push _ _ (lam p.2, p.1)) else (g (proj p.1)).1 p.2 := by
    refine Continuous.if_le hfirst hsecond
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp => ?_
    have h1 : lam p.2 = 1 := by
      simp only [lam, hp]
      rw [mul_div_assoc, div_self hsM.ne']
      norm_num
    rw [h1, (hK (proj p.1)).2 _ hp.le]
    rfl
  let f : C(X, CellValue D E) :=
    ⟨fun z => ((ContinuousMap.curry ⟨_, hjoin⟩) z, (g (proj z)).2),
      (ContinuousMap.curry ⟨_, hjoin⟩).continuous.prodMk
        (continuous_snd.comp (g.continuous.comp proj.continuous))⟩
  have hfix : ∀ w : K, f w.1 = g w := fun w => by
    have hp : ∀ s, ι.push _ _ (s, w.1) = w.1 := fun s => ι.push_fix _ _ s _ w.2
    have hproj : proj w.1 = w := Subtype.ext (hp 1)
    refine Prod.ext (ContinuousMap.ext fun τ => ?_) ((congrArg (fun w => (g w).2) hproj :))
    show (if (τ : ℝ) ≤ 2 * start C.length then _ else _) = _
    split_ifs with h
    · rw [hp, (hK w).2 τ h]
    · rw [hproj]
  refine ⟨f, fun i e z he => ?_, ⟨fun z hy => ?_, fun z τ hτ => ?_, fun z => ?_⟩⟩
  · exact (hfix ⟨z, mem_cellBoundary_face he⟩).trans (hgF i e ⟨z, _⟩ he)
  · exact (hfix ⟨z, .inr hy⟩).trans (hgA ⟨z, _⟩ hy)
  · show (if (τ : ℝ) ≤ 2 * start C.length then _ else _) = _
    rw [if_pos (by linarith)]
    have h0 : lam τ = 0 := by
      simp only [lam]
      exact projIcc_of_le_left _ (by rw [sub_nonpos, div_le_one hsM]; exact hτ)
    simp only [h0, ι.push_zero]
  · show (if ((1 : I) : ℝ) ≤ 2 * start C.length then _ else _) = ι.hocolimMap (g (proj z)).2
    rw [← (hK (proj z)).1]
    split_ifs with h
    · have h1 : lam 1 = 1 := by
        have he : 2 * start C.length = 1 := le_antisymm (two_mul_start_le _) (by simpa using h)
        simp only [lam]
        exact projIcc_of_right_le _ (by
          rw [le_sub_iff_add_le, le_div_iff₀ hsM, Set.Icc.coe_one]; linarith)
      rw [h1, (hK (proj z)).2 _ h]
      rfl
    · rfl

/-- The homotopy colimit of the smaller diagram is based homotopy equivalent to that of the
larger one. -/
theorem areBasedHomotopyEquivalent (ι : DeformableInclusion D E) :
    AreBasedHomotopyEquivalent (Hocolim.basePoint D) (Hocolim.basePoint E) := by
  obtain ⟨Φ, hglue, hΦ⟩ := exists_glued (fun _ C f => ι.IsPush C f) (fun _ _ _ _ _ h => h)
    (fun _ C hΨ hlow => ι.exists_push C hΨ hlow)
    ((ContinuousMap.const I (Hocolim.basePoint E), Hocolim.basePoint D) : CellValue D E)
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_lift hglue
    ((ContinuousMap.const I (Hocolim.basePoint E), Hocolim.basePoint D) : CellValue D E)
    fun C t => by
      refine ((hΦ C).kept (t, E.base _) ⟨_, ι.incl_base _⟩).trans
        (Prod.ext (ContinuousMap.ext fun _ => E.cellClass_base C t) ?_)
      show D.cellClass C (t, ι.retr _ (E.base _)) = _
      rw [← ι.incl_base, ι.retr_incl]
      exact D.cellClass_base C t
  have hincl : ∀ w, ψ (ι.hocolimMap w) = (ContinuousMap.const I (ι.hocolimMap w), w) := by
    intro w
    induction w using Quot.ind with
    | mk w =>
      rcases w with ⟨C, t, p⟩ | u
      · refine ((hψ C (t, ι.incl _ p)).trans ((hΦ C).kept _ ⟨p, rfl⟩)).trans (Prod.ext rfl ?_)
        show D.cellClass C (t, ι.retr _ (ι.incl _ p)) = _
        rw [ι.retr_incl]
        rfl
      · exact hψ₀
  refine ⟨ι.hocolimMap, ⟨fun w => (ψ w).2, continuous_snd.comp ψ.continuous⟩, rfl, congrArg
      Prod.snd hψ₀, ?_, ?_⟩
  · have hid : (ContinuousMap.mk (fun w => (ψ w).2)
        (continuous_snd.comp ψ.continuous)).comp ι.hocolimMap = ContinuousMap.id _ :=
      ContinuousMap.ext fun w => congrArg Prod.snd (hincl w)
    rw [hid]
    exact ContinuousMap.HomotopicRel.refl _
  · refine ContinuousMap.HomotopicRel.symm ⟨{
      toFun := fun p => (ψ p.2).1 p.1
      continuous_toFun :=
        ((continuous_fst.comp ψ.continuous).comp continuous_snd).eval continuous_fst
      map_zero_left := fun w => ?_
      map_one_left := fun w => ?_
      prop' := fun τ w hw => ?_ }⟩
    · induction w using Quot.ind with
      | mk w =>
        rcases w with ⟨C, z⟩ | u
        · exact (congrArg (fun v : CellValue D E => v.1 0) (hψ C z)).trans
            ((hΦ C).wait z 0 (start_pos _).le)
        · exact congrArg (fun v : CellValue D E => v.1 0) hψ₀
    · induction w using Quot.ind with
      | mk w =>
        rcases w with ⟨C, z⟩ | u
        · exact (congrArg (fun v : CellValue D E => v.1 1) (hψ C z)).trans
            (((hΦ C).last z).trans
                (congrArg (fun v : CellValue D E => ι.hocolimMap v.2) (hψ C z)).symm)
        · exact (congrArg (fun v : CellValue D E => v.1 1) hψ₀).trans
            (congrArg (fun v : CellValue D E => ι.hocolimMap v.2) hψ₀).symm
    · obtain rfl : w = Hocolim.basePoint E := hw
      exact congrArg (fun v : CellValue D E => v.1 τ) hψ₀

end DeformableInclusion

end HomotopyCoherentDiagram

end Canon.LinkHomology

end
