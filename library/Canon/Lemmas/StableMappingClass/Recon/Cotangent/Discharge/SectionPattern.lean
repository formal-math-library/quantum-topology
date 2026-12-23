/-
Sections and gluings with a new point as gluings along explicit patterns.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Existence
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage

/-!
# The patterns of sections and gluings with a new point

The value of a section is the gluing of the curve and a sphere with three points, the label at the
join moving to the sphere with the new one; the values of the gluings with a new point on a piece
are gluings in which the last point of the piece is the last of the glued curve.  Both directions
are given, so that charts for gluings serve these maps.

## Main definitions

* `StableMappingClass.Recon.twoPieces`: two curves as a family of pieces.
* `StableMappingClass.Recon.sectionLeg`, `StableMappingClass.Recon.leftLeg`,
  `StableMappingClass.Recon.rightLeg`, `StableMappingClass.Recon.nonsepLeg`: the labels.

## Main results

* `StableMappingClass.Recon.isGluing_twoPieces_iff`: gluings of two curves and presentations.
* `StableMappingClass.Recon.moduliSection_mk_eq_iff`.
* `StableMappingClass.Recon.glueSepMap_left_mk_eq_iff`,
  `StableMappingClass.Recon.glueSepMap_right_mk_eq_iff`,
  `StableMappingClass.Recon.glueNonsepMap_new_mk_eq_iff`.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g g' g₁ g₂ n m n₁ n₂ N₁ N₂ : ℕ}

/-- Two curves as a family of pieces. -/
def twoPieces (A : StableNodalCurve g₁ N₁) (B : StableNodalCurve g₂ N₂) :
    ∀ v : Bool, StableNodalCurve (cond v g₂ g₁) (cond v N₂ N₁) := fun v =>
  Bool.rec (motive := fun v => StableNodalCurve (cond v g₂ g₁) (cond v N₂ N₁)) A B v

/-- A label of one of two curves, as a point of their disjoint union. -/
def labelPoint (A : StableNodalCurve g₁ N₁) (B : StableNodalCurve g₂ N₂)
    (x : Σ v : Bool, Fin (cond v N₂ N₁)) : A.carrier ⊕ B.carrier :=
  Bool.rec (motive := fun v => Fin (cond v N₂ N₁) → A.carrier ⊕ B.carrier)
    (fun k => Sum.inl (A.mark k)) (fun k => Sum.inr (B.mark k)) x.1 x.2

/-- **Gluings of two curves** are the curves presented by their disjoint union. -/
theorem isGluing_twoPieces_iff {A : StableNodalCurve g₁ N₁} {B : StableNodalCurve g₂ N₂}
    {C : StableNodalCurve g n} {p : Fin N₁} {q : Fin N₂}
    {leg : Fin n → Σ v : Bool, Fin (cond v N₂ N₁)}
    (hcov : ∀ x, x ∈ range leg ∨ x = ⟨false, p⟩ ∨ x = ⟨true, q⟩) :
    C.IsGluing (twoPieces A B) {s(⟨false, p⟩, ⟨true, q⟩)} leg ↔
      IsPresented C (Sym2.map Sum.inl '' A.nodePairs ∪ Sym2.map Sum.inr '' B.nodePairs ∪
        {s(Sum.inl (A.mark p), Sum.inr (B.mark q))}) fun j => labelPoint A B (leg j) := by
  refine ⟨fun h => IsPresented.glueTwo (Cs := twoPieces A B) (isPresented_self A)
    (isPresented_self B) h, fun ⟨e, he, hme⟩ => ?_⟩
  refine ⟨fun x => (hcov x).imp id ?_, fun v => Bool.rec
    (motive := fun v => (twoPieces A B v).carrier → C.carrier)
    (fun a => e.toEquiv (Sum.inl a)) (fun b => e.toEquiv (Sum.inr b)) v, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    exacts [⟨_, rfl, Sym2.mem_mk_left _ _⟩, ⟨_, rfl, Sym2.mem_mk_right _ _⟩]
  · rintro (_ | _)
    exacts [⟨e.mdifferentiable_toFun.comp ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero),
      (biholHomeomorph e).isOpenEmbedding.comp IsOpenEmbedding.inl⟩,
      ⟨e.mdifferentiable_toFun.comp ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero),
        (biholHomeomorph e).isOpenEmbedding.comp IsOpenEmbedding.inr⟩]
  · refine ⟨?_, fun z => ?_⟩
    · rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ h
      · exact congrArg _ (Sum.inl_injective (e.toEquiv.injective h))
      · exact absurd (e.toEquiv.injective h) Sum.inl_ne_inr
      · exact absurd (e.toEquiv.injective h) Sum.inr_ne_inl
      · exact congrArg _ (Sum.inr_injective (e.toEquiv.injective h))
    · obtain ⟨x | x, rfl⟩ := e.toEquiv.surjective z
      exacts [⟨⟨false, x⟩, rfl⟩, ⟨⟨true, x⟩, rfl⟩]
  · rw [← he, image_union, image_union, image_singleton, image_singleton, Sym2.map_mk,
      Sym2.map_mk, ← image_comp, ← image_comp]
    congr 1
    ext z
    simp only [mem_union, mem_iUnion, Bool.exists_bool, comp_def, Sym2.map_map]
    exact Iff.rfl
  · intro j
    refine (hme j).trans ?_
    dsimp only
    rcases leg j with ⟨_ | _, k⟩ <;> rfl

/-- A curve with the class of a gluing is one. -/
theorem isGluing_of_mk_eq {ι : Type} {gs ns : ι → ℕ}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} {C D : StableNodalCurve g n}
    (hD : D.IsGluing Cs joins leg)
    (h : StableNodalCurve.Moduli.mk D = StableNodalCurve.Moduli.mk C) :
    C.IsGluing Cs joins leg :=
  isGluing_of_isomorphic hD (mk_eq_mk_iff.1 h)

/-- A class which is that of a curve presented as a gluing consists of the gluings. -/
private theorem eq_mk_iff_of_presented {A : StableNodalCurve g₁ N₁} {B : StableNodalCurve g₂ N₂}
    {C D : StableNodalCurve g n} {p : Fin N₁} {q : Fin N₂}
    {leg : Fin n → Σ v : Bool, Fin (cond v N₂ N₁)} {x : StableNodalCurve.Moduli g n}
    (hcov : ∀ x, x ∈ range leg ∨ x = ⟨false, p⟩ ∨ x = ⟨true, q⟩) (hD : x = .mk D)
    (hP : IsPresented D (Sym2.map Sum.inl '' A.nodePairs ∪ Sym2.map Sum.inr '' B.nodePairs ∪
      {s(Sum.inl (A.mark p), Sum.inr (B.mark q))}) fun j => labelPoint A B (leg j)) :
    x = .mk C ↔ C.IsGluing (twoPieces A B) {s(⟨false, p⟩, ⟨true, q⟩)} leg :=
  ⟨fun h => isGluing_of_mk_eq ((isGluing_twoPieces_iff hcov).2 hP) (hD.symm.trans h),
    fun h => hD.trans (mk_eq_of_isGluing ((isGluing_twoPieces_iff hcov).2 hP) h fun _ => rfl)⟩

/-! ### The section -/

/-- The labels of a section: the label `i` and the new one are on the sphere. -/
def sectionLeg (i : Fin (m + 1)) : Fin (m + 2) → Σ v : Bool, Fin (cond v 3 (m + 1)) :=
  update (Fin.snoc (fun l => ⟨false, l⟩) ⟨true, (1 : Fin 3)⟩) i.castSucc ⟨true, (0 : Fin 3)⟩

/-- **The values of a section** are the gluings with a sphere at the point. -/
theorem moduliSection_mk_eq_iff (i : Fin (m + 1)) (S : StableNodalCurve 0 3)
    (A : StableNodalCurve g (m + 1)) (C : StableNodalCurve g (m + 2)) :
    moduliSection g i (.mk S) (.mk A) = .mk C ↔
      C.IsGluing (twoPieces A S) {s(⟨false, i⟩, ⟨true, (2 : Fin 3)⟩)} (sectionLeg i) := by
  obtain ⟨D, hD, hP⟩ := exists_presented_moduliSection (isPresented_self A) (isPresented_self S) i
  have hleg : ∀ j, labelPoint A S (sectionLeg i j) =
      update (Fin.snoc (fun l => Sum.inl (A.mark l)) (Sum.inr (S.mark 1)) :
        Fin (m + 2) → A.carrier ⊕ S.carrier) i.castSucc (Sum.inr (S.mark 0)) j := fun j => by
    induction j using Fin.lastCases with
    | last =>
      rw [sectionLeg, update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last,
        update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]
      rfl
    | cast l =>
      rcases eq_or_ne l i with rfl | hl
      · rw [sectionLeg, update_self, update_self]
        rfl
      · rw [sectionLeg, update_of_ne ((Fin.castSucc_injective _).ne hl), Fin.snoc_castSucc,
          update_of_ne ((Fin.castSucc_injective _).ne hl), Fin.snoc_castSucc]
        rfl
  refine eq_mk_iff_of_presented (fun x => ?_) hD
    (by rw [show (fun j => labelPoint A S (sectionLeg i j)) = _ from funext hleg]; exact hP)
  obtain ⟨_ | _, k⟩ := x
  · rcases eq_or_ne k i with rfl | hk
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨k.castSucc, by
        rw [sectionLeg, update_of_ne ((Fin.castSucc_injective _).ne hk), Fin.snoc_castSucc]⟩
  · fin_cases k
    · exact Or.inl ⟨i.castSucc, by rw [sectionLeg, update_self]; rfl⟩
    · exact Or.inl ⟨Fin.last (m + 1), by
        rw [sectionLeg, update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]; rfl⟩
    · exact Or.inr (Or.inr rfl)

/-! ### Gluing with a new point on a piece -/

/-- The labels of a separating gluing with the new point on the first curve. -/
def leftLeg (h' : n₁ + n₂ = m + 1) :
    Fin (m + 2) → Σ v : Bool, Fin (cond v (n₂ + 1) (n₁ + 2)) :=
  Fin.lastCases ⟨false, Fin.last (n₁ + 1)⟩ fun j =>
    Sum.elim (fun k => ⟨false, k.castSucc.castSucc⟩) (fun l => ⟨true, l.castSucc⟩)
      (finSumFinEquiv.symm (Fin.cast h'.symm j))

/-- **The values of separating gluing with the new point on the first curve.** -/
theorem glueSepMap_left_mk_eq_iff (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h'' : n₁ + 1 + n₂ = m + 2) (A : StableNodalCurve g₁ (n₁ + 2))
    (B : StableNodalCurve g₂ (n₂ + 1)) (C : StableNodalCurve g (m + 2)) :
    relabelMap g (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (m + 1)))⁻¹
        (glueSepMap h h'' (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
          (.mk A), .mk B)) = .mk C ↔
      C.IsGluing (twoPieces A B) {s(⟨false, (Fin.last n₁).castSucc⟩, ⟨true, Fin.last n₂⟩)}
        (leftLeg h') := by
  set c : Equiv.Perm (Fin (m + 2)) := Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (m + 1)) with hc
  obtain ⟨A', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A)
    (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
  obtain ⟨G, k₂, p₂⟩ := exists_presented_glueSepMap p₁ (isPresented_self B) h h''
  obtain ⟨R, k₃, p₃⟩ := exists_presented_relabelMap p₂ c⁻¹
  rw [k₁, k₂, k₃]
  refine eq_mk_iff_of_presented (fun x => ?_) rfl ?_
  · obtain ⟨_ | _, k⟩ := x
    · induction k using Fin.lastCases with
      | last => exact Or.inl ⟨Fin.last (m + 1), Fin.lastCases_last⟩
      | cast k =>
        induction k using Fin.lastCases with
        | last => exact Or.inr (Or.inl rfl)
        | cast k => exact Or.inl ⟨(Fin.cast h' (Fin.castAdd n₂ k)).castSucc, by simp [leftLeg]⟩
    · induction k using Fin.lastCases with
      | last => exact Or.inr (Or.inr rfl)
      | cast k => exact Or.inl ⟨(Fin.cast h' (Fin.natAdd n₁ k)).castSucc, by simp [leftLeg]⟩
  · simp only [Equiv.symm_swap, Equiv.swap_apply_right] at p₃
    convert p₃ using 1
    funext j
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
    induction j using Fin.lastCases with
    | last =>
      rw [hc, Fin.cycleIcc_of_last (Fin.le_last _),
        show finSumFinEquiv.symm (Fin.cast h''.symm (⟨n₁, by omega⟩ : Fin (m + 2))) =
          Sum.inl (Fin.last n₁) by rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp),
        Sum.elim_inl, Equiv.swap_apply_left, leftLeg, Fin.lastCases_last]
      rfl
    | cast j =>
      have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
        j.castSucc (Fin.castSucc_lt_last j)
      rw [← hc] at hv
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h' j' = j := ⟨Fin.cast h'.symm j, Fin.ext rfl⟩
      rw [leftLeg, Fin.lastCases_castSucc]
      induction j using Fin.addCases with
      | left k =>
        rw [show finSumFinEquiv.symm (Fin.cast h''.symm
            (c (Fin.cast h' (Fin.castAdd n₂ k)).castSucc)) = Sum.inl k.castSucc by
          rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega, Sum.elim_inl,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp; omega))]
        rw [show finSumFinEquiv.symm (Fin.cast h'.symm (Fin.cast h' (Fin.castAdd n₂ k))) = Sum.inl k
          from finSumFinEquiv_symm_apply_castAdd k]
        rfl
      | right k =>
        rw [show finSumFinEquiv.symm (Fin.cast h''.symm
            (c (Fin.cast h' (Fin.natAdd n₁ k)).castSucc)) = Sum.inr k by
          rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega]
        rw [show finSumFinEquiv.symm (Fin.cast h'.symm (Fin.cast h' (Fin.natAdd n₁ k))) = Sum.inr k
          from finSumFinEquiv_symm_apply_natAdd k]
        rfl

/-- The labels of a separating gluing with the new point on the second curve. -/
def rightLeg (h' : n₁ + n₂ = m + 1) :
    Fin (m + 2) → Σ v : Bool, Fin (cond v (n₂ + 2) (n₁ + 1)) :=
  Fin.lastCases ⟨true, Fin.last (n₂ + 1)⟩ fun j =>
    Sum.elim (fun k => ⟨false, k.castSucc⟩) (fun l => ⟨true, l.castSucc.castSucc⟩)
      (finSumFinEquiv.symm (Fin.cast h'.symm j))

/-- **The values of separating gluing with the new point on the second curve.** -/
theorem glueSepMap_right_mk_eq_iff (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h'' : n₁ + (n₂ + 1) = m + 2) (A : StableNodalCurve g₁ (n₁ + 1))
    (B : StableNodalCurve g₂ (n₂ + 2)) (C : StableNodalCurve g (m + 2)) :
    glueSepMap h h'' (.mk A,
        relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))) (.mk B)) = .mk C ↔
      C.IsGluing (twoPieces A B) {s(⟨false, Fin.last n₁⟩, ⟨true, (Fin.last n₂).castSucc⟩)}
        (rightLeg h') := by
  obtain ⟨B', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self B)
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R, k₂, p₂⟩ := exists_presented_glueSepMap (isPresented_self A) p₁ h h''
  rw [k₁, k₂]
  refine eq_mk_iff_of_presented (fun x => ?_) rfl ?_
  · obtain ⟨_ | _, k⟩ := x
    · induction k using Fin.lastCases with
      | last => exact Or.inr (Or.inl rfl)
      | cast k => exact Or.inl ⟨(Fin.cast h' (Fin.castAdd n₂ k)).castSucc, by simp [rightLeg]⟩
    · induction k using Fin.lastCases with
      | last => exact Or.inl ⟨Fin.last (m + 1), Fin.lastCases_last⟩
      | cast k =>
        induction k using Fin.lastCases with
        | last => exact Or.inr (Or.inr rfl)
        | cast k => exact Or.inl ⟨(Fin.cast h' (Fin.natAdd n₁ k)).castSucc, by simp [rightLeg]⟩
  · simp only [Equiv.symm_swap, Equiv.swap_apply_right] at p₂
    convert p₂ using 1
    funext j
    induction j using Fin.lastCases with
    | last =>
      rw [show finSumFinEquiv.symm (Fin.cast h''.symm (Fin.last (m + 1))) =
          Sum.inr (Fin.last n₂) by
        rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp),
        Sum.elim_inr, Equiv.swap_apply_left, rightLeg, Fin.lastCases_last]
      rfl
    | cast j =>
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h' j' = j := ⟨Fin.cast h'.symm j, Fin.ext rfl⟩
      rw [rightLeg, Fin.lastCases_castSucc]
      induction j using Fin.addCases with
      | left k =>
        rw [show finSumFinEquiv.symm (Fin.cast h''.symm
            (Fin.cast h' (Fin.castAdd n₂ k)).castSucc) = Sum.inl k by
          rw [Equiv.symm_apply_eq]; ext; simp]
        rw [show finSumFinEquiv.symm (Fin.cast h'.symm (Fin.cast h' (Fin.castAdd n₂ k))) = Sum.inl k
          from finSumFinEquiv_symm_apply_castAdd k]
        rfl
      | right k =>
        rw [show finSumFinEquiv.symm (Fin.cast h''.symm
            (Fin.cast h' (Fin.natAdd n₁ k)).castSucc) = Sum.inr k.castSucc by
          rw [Equiv.symm_apply_eq]; ext; simp, Sum.elim_inr,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp; omega))]
        rw [show finSumFinEquiv.symm (Fin.cast h'.symm (Fin.cast h' (Fin.natAdd n₁ k))) = Sum.inr k
          from finSumFinEquiv_symm_apply_natAdd k]
        rfl

/-- The labels of a non-separating gluing with a new point. -/
def nonsepLeg (n : ℕ) : Fin (n + 1) → Σ _ : Unit, Fin (n + 3) :=
  Fin.lastCases ⟨(), Fin.last (n + 2)⟩ fun j => ⟨(), j.castSucc.castSucc.castSucc⟩

/-- **The values of non-separating gluing with a new point.** -/
theorem glueNonsepMap_new_mk_eq_iff (h : g' + 1 = g) (A : StableNodalCurve g' (n + 3))
    (C : StableNodalCurve g (n + 1)) :
    glueNonsepMap (n := n + 1) h
        (relabelMap g' (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))) (.mk A)) =
          .mk C ↔
      C.IsGluing (ι := Unit) (fun _ => A)
        {s(⟨(), (Fin.last n).castSucc.castSucc⟩, ⟨(), (Fin.last (n + 1)).castSucc⟩)}
        (nonsepLeg n) := by
  set c : Equiv.Perm (Fin (n + 3)) :=
    Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) with hc
  have hv : ∀ u : Fin (n + 3), u < Fin.last (n + 2) → (c u).val = if u.val < n then u.val
      else u.val + 1 := fun u hu => by
    simpa [hc] using cycleIcc_apply_val (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) u hu
  have hlast : c (Fin.last (n + 2)) = (Fin.last n).castSucc.castSucc :=
    Fin.cycleIcc_of_last (Fin.le_last _)
  have hlow : ∀ k : Fin n, c.symm k.castSucc.castSucc.castSucc =
      k.castSucc.castSucc.castSucc := fun k => (Equiv.symm_apply_eq c).2 <| Fin.ext (by
    have := hv k.castSucc.castSucc.castSucc (Fin.castSucc_lt_last _)
    simp at this ⊢; omega)
  have hj₁ : c.symm (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.castSucc :=
    (Equiv.symm_apply_eq c).2 <| Fin.ext (by
      have := hv (Fin.last n).castSucc.castSucc (Fin.castSucc_lt_last _)
      simp at this ⊢; omega)
  have hj₂ : c.symm (Fin.last (n + 2)) = (Fin.last (n + 1)).castSucc :=
    (Equiv.symm_apply_eq c).2 <| Fin.ext (by
      have := hv (Fin.last (n + 1)).castSucc (Fin.castSucc_lt_last _)
      simp at this ⊢; omega)
  have hj₃ : c.symm (Fin.last n).castSucc.castSucc = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq c).2 hlast.symm
  obtain ⟨A', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A) c
  obtain ⟨R, k₂, e, he, hme⟩ := exists_presented_glueNonsepMap (n := n + 1) p₁ h
  rw [k₁, k₂]
  have hR : R.IsGluing (ι := Unit) (fun _ => A)
      {s(⟨(), (Fin.last n).castSucc.castSucc⟩, ⟨(), (Fin.last (n + 1)).castSucc⟩)}
      (nonsepLeg n) := by
    refine ⟨fun x => ?_, fun _ => e.toEquiv,
      fun _ => ⟨e.mdifferentiable_toFun, (biholHomeomorph e).isOpenEmbedding⟩,
      e.toEquiv.bijective.comp ⟨fun x y hxy => Sigma.ext rfl (heq_of_eq hxy),
        fun x => ⟨⟨(), x⟩, rfl⟩⟩, ?_, fun j => ?_⟩
    · obtain ⟨⟨⟩, k⟩ := x
      induction k using Fin.lastCases with
      | last => exact Or.inl ⟨Fin.last n, Fin.lastCases_last⟩
      | cast k =>
        induction k using Fin.lastCases with
        | last => exact Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩
        | cast k =>
          induction k using Fin.lastCases with
          | last => exact Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩
          | cast k => exact Or.inl ⟨k.castSucc, Fin.lastCases_castSucc _⟩
    · rw [← he, image_union, image_singleton, image_singleton, Sym2.map_mk, Sym2.map_mk,
        iUnion_const, hj₁, hj₂]
    · refine (hme j).trans ?_
      induction j using Fin.lastCases with
      | last => simp [nonsepLeg, hj₃]
      | cast k => simp [nonsepLeg, hlow]
  exact ⟨fun h => isGluing_of_mk_eq hR h, fun h => mk_eq_of_isGluing hR h fun _ => rfl⟩

end StableMappingClass.Recon
