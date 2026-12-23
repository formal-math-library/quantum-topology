import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.Cut

/-!
# Stages of a cut nerve

In the nerve of a cut category the objects outside both pieces of a chain come first. With a given
subcomplex, the stages are cut out by how far they go and by the arrows from the last one to the
later objects; enlarging the allowed arrows by one piece pairs the new chains by reflection.

## Main definitions

* `Canon.IsReflectiveCut.stage`, `Canon.IsReflectiveCut.IsTailed`,
  `Canon.IsReflectiveCut.IsDeletionInvariant`

## Main results

* `Canon.IsReflectiveCut.mem_stage_iff`, `Canon.IsReflectiveCut.data_stage`
-/

open CategoryTheory Simplicial Opposite

namespace Canon.IsReflectiveCut

open NerveReflection (IsReflection IsEntry IsInserted)

variable {E : Type} [SmallCategory E] (PL PR : E → Prop) (S : (nerve E).Subcomplex)

/-- The subcomplex does not see the omission of a reflection into a part of the cut. -/
def IsDeletionInvariant : Prop :=
  ∀ (k : ℕ) (x : (nerve E) _⦋k + 1⦌) (i : Fin (k + 1)) (P : E → Prop),
    x ∈ (nerve E).nonDegenerate (k + 1) → IsPart PL PR P →
    ¬P ((x : ComposableArrows E (k + 1)).obj i.castSucc) →
    IsReflection P ((x : ComposableArrows E (k + 1)).map (homOfLE (Fin.castSucc_le_succ i))) →
      (nerve E).δ i.succ x ∈ S.obj _ → x ∈ S.obj _

/-- After the vertex `p` the objects lie in the pieces and, if that vertex does not, the arrows
from it to them are allowed. -/
def IsTailed (W : Arrow E → Prop) (p : ℕ) {k : ℕ} (x : ComposableArrows E k) : Prop :=
  (∀ i : Fin (k + 1), p < i → PL (x.obj i) ∨ PR (x.obj i)) ∧
    ∀ (j i : Fin (k + 1)) (h : j ≤ i), (j : ℕ) = p → p < (i : ℕ) →
      ¬PL (x.obj j) → ¬PR (x.obj j) → W (Arrow.mk (x.map (homOfLE h)))

/-- From the vertex `q` on the objects lie in the pieces. -/
def IsInsideFrom (q : ℕ) {k : ℕ} (x : ComposableArrows E k) : Prop :=
  ∀ i : Fin (k + 1), q ≤ i → PL (x.obj i) ∨ PR (x.obj i)

variable {PL PR}

/-- The subcomplex with the chains degenerate to nondegenerate ones with a property. -/
def stage (Φ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop) : (nerve E).Subcomplex where
  obj m := {x | x ∈ S.obj m ∨ ∃ (k : ℕ) (y : (nerve E).nonDegenerate k) (g : m.unop ⟶ ⦋k⦌),
    Φ (y.1 : ComposableArrows E k) ∧ (nerve E).map g.op y.1 = x}
  map a _ hx := hx.elim (fun hx ↦ Or.inl (S.map a hx)) fun ⟨k, y, g, hy, e⟩ ↦
    Or.inr ⟨k, y, a.unop ≫ g, hy,
      ((nerve E).map_comp_apply g.op a y.1).trans (congrArg ((nerve E).map a) e)⟩

theorem le_stage (Φ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop) : S ≤ stage S Φ :=
  fun _ _ hx ↦ Or.inl hx

theorem stage_mono {Φ Ψ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop}
    (h : ∀ ⦃k : ℕ⦄ (x : ComposableArrows E k), Φ x → Ψ x) : stage S Φ ≤ stage S Ψ :=
  fun _ _ hx ↦ hx.imp id fun ⟨k, y, g, hy, e⟩ ↦ ⟨k, y, g, h _ hy, e⟩

theorem mem_stage_of_nonDegenerate {Φ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop} {k : ℕ}
    {x : (nerve E) _⦋k⦌} (hx : x ∈ (nerve E).nonDegenerate k)
    (h : Φ (x : ComposableArrows E k)) : x ∈ (stage S Φ).obj _ :=
  Or.inr ⟨k, ⟨x, hx⟩, 𝟙 _, h, (nerve E).map_id_apply _ x⟩

/-- Properties passed on to faces. -/
def IsFaceClosed (Φ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop) : Prop :=
  ∀ ⦃k l : ℕ⦄ (y : (nerve E) _⦋k⦌) (f : ⦋l⦌ ⟶ ⦋k⦌) [Mono f],
    Φ (y : ComposableArrows E k) → Φ ((nerve E).map f.op y : ComposableArrows E l)

/-- A nondegenerate chain lies in a stage of a property passed on to faces only by having it. -/
theorem mem_stage_iff {Φ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop} (hΦ : IsFaceClosed Φ) {k : ℕ}
    {x : (nerve E) _⦋k⦌} (hx : x ∈ (nerve E).nonDegenerate k) :
    x ∈ (stage S Φ).obj _ ↔ x ∈ S.obj _ ∨ Φ (x : ComposableArrows E k) := by
  refine ⟨fun h ↦ h.imp id fun ⟨l, y, g, hy, e⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ Or.inl h)
    (mem_stage_of_nonDegenerate S hx)⟩
  have := (nerve E).mono_of_nonDegenerate ⟨x, hx⟩ g y.1 e
  exact e ▸ hΦ y.1 g hy

theorem le_apply_of_mono {k l : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) [Mono f] (i : Fin (l + 1)) :
    (i : ℕ) ≤ f.toOrderHom i := by
  have hf := f.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.1 ‹_›)
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h' : (⟨i, by omega⟩ : Fin (l + 1)) < ⟨i + 1, hi⟩ := Fin.mk_lt_mk.2 (Nat.lt_succ_self i)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Fin.lt_def.1 (hf h')))

theorem isFaceClosed_isInsideFrom (q : ℕ) :
    IsFaceClosed (E := E) fun _ x ↦ IsInsideFrom PL PR q x :=
  fun _ _ _ f _ hy i hi ↦ hy _ (hi.trans (le_apply_of_mono f i))

theorem isFaceClosed_isTailed (W : Arrow E → Prop) (p : ℕ) :
    IsFaceClosed (E := E) fun _ x ↦ IsTailed PL PR W p x := by
  intro k l y f _ hy
  refine ⟨fun i hi ↦ hy.1 _ (hi.trans_le (le_apply_of_mono f i)), fun j i h hj hi hl hr ↦ ?_⟩
  have hj' : (f.toOrderHom j : ℕ) = p := by
    refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hj.ge.trans (le_apply_of_mono f j))
    exact (hy.1 _ hlt).elim hl hr
  exact hy.2 (f.toOrderHom j) (f.toOrderHom i) (f.toOrderHom.monotone h) hj'
    (hi.trans_le (le_apply_of_mono f i)) hl hr

variable {S} {p : ℕ}

/-- A chain whose vertex `p` is in the pieces is inside from there. -/
theorem IsTailed.isInsideFrom {W : Arrow E → Prop} {k : ℕ} {x : ComposableArrows E k}
    (hx : IsTailed PL PR W p x)
    (hp : ∀ j : Fin (k + 1), (j : ℕ) = p → PL (x.obj j) ∨ PR (x.obj j)) :
    IsInsideFrom PL PR p x :=
  fun i hi ↦ (eq_or_lt_of_le hi).elim (fun e ↦ hp i e.symm) (hx.1 i)

theorem IsInsideFrom.isTailed {W : Arrow E → Prop} {k : ℕ} {x : ComposableArrows E k}
    (hx : IsInsideFrom PL PR p x) : IsTailed PL PR W p x :=
  ⟨fun i hi ↦ hx i hi.le, fun j _ _ hj _ hl hr ↦ ((hx j hj.ge).elim hl hr).elim⟩

variable (h : IsReflectiveCut PL PR)
include h

/-- Enlarging the allowed arrows by those into a part of the cut pairs the new chains by the
reflection into that part, when the units are allowed and the arrows through a reflection from
an allowed object outside that part stay allowed. -/
theorem data_stage (hS : IsDeletionInvariant PL PR S) {P : E → Prop} (hP : IsPart PL PR P)
    {W W' : Arrow E → Prop} (hW'P : ∀ a, W' a → ¬W a → P a.right) (hPW' : ∀ a, P a.right → W' a)
    (hunit : ∀ {y z : E} (η : y ⟶ z), ¬PL y → ¬PR y → IsReflection P η → W (Arrow.mk η))
    (hentry : ∀ {y e z : E} (f : y ⟶ e) (g : e ⟶ z), ¬PL y → ¬PR y → ¬P e → (PL e ∨ PR e) →
      W' (Arrow.mk f) → IsReflection P g → W (Arrow.mk (f ≫ g))) :
    NerveReflection.Data P (refl P) (stage S fun _ x ↦ IsTailed PL PR W p x)
      (stage S fun _ x ↦ IsTailed PL PR W' p x) := by
  have hmem : ∀ {y z : E}, (y ⟶ z) → P y → P z := fun f ↦ h.mem_of_hom hP f
  have houter : ∀ {y : E}, ¬PL y → ¬PR y → ¬P y := fun hl hr hy ↦ by
    rcases hP with rfl | rfl | rfl
    exacts [hl hy, hr hy, hl hy.1]
  have hin : ∀ {y : E}, P y → PL y ∨ PR y := fun hy ↦ by
    rcases hP with rfl | rfl | rfl
    exacts [Or.inl hy, Or.inr hy, Or.inl hy.1]
  have bad : ∀ {k : ℕ} {x : (nerve E) _⦋k⦌}, x ∈ (nerve E).nonDegenerate k →
      x ∈ (stage S fun _ x ↦ IsTailed PL PR W' p x).obj _ →
      x ∉ (stage S fun _ x ↦ IsTailed PL PR W p x).obj _ →
      x ∉ S.obj _ ∧ IsTailed PL PR W' p (x : ComposableArrows E k) ∧
        ∃ (j i : Fin (k + 1)) (hji : j ≤ i), (j : ℕ) = p ∧ p < (i : ℕ) ∧
          ¬PL ((x : ComposableArrows E k).obj j) ∧ ¬PR ((x : ComposableArrows E k).obj j) ∧
          ¬W (Arrow.mk ((x : ComposableArrows E k).map (homOfLE hji))) ∧
          P ((x : ComposableArrows E k).obj i) := by
    intro k x hx hxT hxS
    have hxS' : x ∉ S.obj _ := fun h ↦ hxS (Or.inl h)
    have hT := ((mem_stage_iff S (isFaceClosed_isTailed W' p) hx).1 hxT).resolve_left hxS'
    have hnot := fun h ↦ hxS ((mem_stage_iff S (isFaceClosed_isTailed W p) hx).2 (Or.inr h))
    refine ⟨hxS', hT, ?_⟩
    by_contra hbad
    refine hnot ⟨hT.1, fun j i hji hj hi hl hr ↦ ?_⟩
    by_contra hW
    exact hbad ⟨j, i, hji, hj, hi, hl, hr, hW, hW'P _ (hT.2 j i hji hj hi hl hr) hW⟩
  have hstep : ∀ {k : ℕ} {x : ComposableArrows E k} {q : Fin k}, IsEntry P x q →
      NerveChain.step x q = refl P (x.obj q.castSucc) →
        IsReflection P (x.map (homOfLE (Fin.castSucc_le_succ q))) := fun {k x q} hq e ↦ by
    obtain ⟨L, η, hη, e'⟩ := exists_refl_eq
      (h.exists_reflection hP hq.1 hq.2 (x.map (homOfLE (Fin.castSucc_le_succ q))))
    obtain ⟨_, rfl, ee⟩ := (Arrow.mk_eq_mk_iff _ _).1 (e.trans e')
    exact (by simpa using ee : x.map _ = η) ▸ hη
  refine
    { mem_of_hom := fun f hy ↦ hmem f hy
      exists_reflection := fun hy hz f ↦ exists_refl_eq (h.exists_reflection hP hy hz f)
      exists_entry := fun k x hx hxT hxS ↦ ?_
      entry_lt := fun k x q hx hxT hxS hq e ↦ ?_
      omit_notMem := fun k x q hx hxT hxS hI hδ ↦ ?_
      insert_mem := fun k x q hx hI hxT hxS ↦ ?_ }
  · obtain ⟨-, -, j, i, hji, -, -, hl, hr, -, hi⟩ := bad hx hxT hxS
    classical
    let z : ComposableArrows E k := x
    let e := Fin.find (fun a ↦ P (z.obj a)) ⟨i, hi⟩
    have he : P (z.obj e) := Fin.find_spec (p := fun a ↦ P (z.obj a)) ⟨i, hi⟩
    have hje : j < e := not_le.1 fun hle ↦ houter hl hr (hmem (z.map (homOfLE hle)) he)
    obtain ⟨q, hq⟩ : ∃ q : Fin k, q.succ = e :=
      ⟨⟨e - 1, by rw [Fin.lt_def] at hje; omega⟩, Fin.ext (by rw [Fin.lt_def] at hje; simp; omega)⟩
    exact ⟨q, Fin.find_min ⟨i, hi⟩ (hq ▸ Fin.castSucc_lt_succ), hq ▸ he⟩
  · obtain ⟨hxS', hT, j, i, hji, hj, hi, hl, hr, hW, hPi⟩ := bad hx hxT hxS
    by_contra hlast
    let z : ComposableArrows E k := x
    have hqi : i = q.succ := by
      refine le_antisymm (Fin.le_def.2 (by have := i.isLt; simp; omega)) (not_lt.1 fun hlt ↦ ?_)
      exact hq.1 (hmem (z.map (homOfLE (show i ≤ q.castSucc from Fin.le_def.2 (by
        rw [Fin.lt_def] at hlt; simp at hlt ⊢; omega)))) hPi)
    subst hqi
    have hjq : j ≤ q.castSucc := Fin.le_def.2 (by simp at hi ⊢; omega)
    refine hW ?_
    rcases hjq.eq_or_lt with rfl | hlt
    · exact hunit _ hl hr (hstep hq e)
    · have hpq : p < (q.castSucc : ℕ) := hj ▸ Fin.lt_def.1 hlt
      rw [show z.map (homOfLE hji) = z.map (homOfLE hjq) ≫ z.map (homOfLE (Fin.castSucc_le_succ q))
        from z.map_comp _ _]
      exact hentry _ _ hl hr hq.1 (hT.1 _ hpq) (hT.2 j _ hjq hj hpq hl hr) (hstep hq e)
  · obtain ⟨hxS', hT, j, i, hji, hj, hi, hl, hr, hW, hPi⟩ := bad hx hxT hxS
    let z : ComposableArrows E (k + 1) := x
    have hη := hstep hI.entry hI.step
    have hδS : (nerve E).δ q.castSucc.succ x ∉ S.obj _ := fun hS' ↦
      hxS' (hS k x q.castSucc P hx hP hI.entry.1 hη hS')
    have hnd := hI.face_mem_nonDegenerate hmem hx
    have hF := ((mem_stage_iff S (isFaceClosed_isTailed W p) hnd).1 hδ).resolve_left hδS
    have hjq : j ≤ q.castSucc.castSucc := not_lt.1 fun hlt ↦ houter hl hr
      (hmem (z.map (homOfLE (show q.castSucc.succ ≤ j from Fin.le_def.2 (by
        rw [Fin.lt_def] at hlt; simp at hlt ⊢; omega)))) hI.entry.2)
    by_cases hiq : i = q.castSucc.succ
    · subst hiq
      refine hW ?_
      rcases hjq.eq_or_lt with rfl | hlt
      · exact hunit _ hl hr hη
      · have hpq : p < (q.castSucc.castSucc : ℕ) := hj ▸ Fin.lt_def.1 hlt
        rw [show z.map (homOfLE hji) =
          z.map (homOfLE hjq) ≫ z.map (homOfLE (Fin.castSucc_le_succ q.castSucc))
          from z.map_comp _ _]
        exact hentry _ _ hl hr hI.entry.1 (hT.1 _ hpq) (hT.2 j _ hjq hj hpq hl hr) hη
    · obtain ⟨j', hj'⟩ : ∃ j' : Fin (k + 1), j'.castSucc = j :=
        ⟨⟨j, by have := Fin.le_def.1 hjq; simp at this; omega⟩, rfl⟩
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hiq
      have hej : q.castSucc.succ.succAbove j' = j :=
        (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by
          have := Fin.le_def.1 hjq; subst hj'; simp at this ⊢; omega))).trans hj'
      have hji' : j' ≤ i' := by
        rw [← (Fin.strictMono_succAbove q.castSucc.succ).le_iff_le, hej, hi']
        exact hji
      refine hW ?_
      rw [← NerveChain.map_arrow z hej hi' (homOfLE ((Fin.strictMono_succAbove _).monotone hji'))]
      refine hF.2 j' i' hji' (by rw [← hj, ← hj']; rfl) ?_ (by
        show ¬PL (z.obj (q.castSucc.succ.succAbove j')); rwa [hej]) (by
        show ¬PR (z.obj (q.castSucc.succ.succAbove j')); rwa [hej])
      have : (j' : ℕ) < i' := Fin.lt_def.1 (lt_of_le_of_ne hji' fun e ↦ by
        subst e; rw [hej] at hi'; subst hi'; omega)
      rw [← hj, ← hj']
      exact this
  · let y : ComposableArrows E k := NerveInsertion.face x q
    let z : ComposableArrows E (k + 1) := x
    have hnd := hI.face_mem_nonDegenerate hmem hx
    obtain ⟨-, hT, j, i, hji, hj, hi, hl, hr, hW, hPi⟩ := bad hnd hxT hxS
    have hsucc : ∀ a : Fin (k + 1), (a : ℕ) ≤ q → q.castSucc.succ.succAbove a = a.castSucc :=
      fun a ha ↦ Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega))
    have hjq : (j : ℕ) ≤ q := by
      by_contra hlt
      refine houter hl hr (hmem (y.map (homOfLE (show q.succ ≤ j from Fin.le_def.2 (by
        simp; omega)))) ?_)
      exact (hI.entry_face hmem).2
    refine mem_stage_of_nonDegenerate S hx ⟨fun a ha ↦ ?_, fun a b hab ha hb hla hra ↦ ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove q.castSucc.succ a with rfl | ⟨a', rfl⟩
      · exact hin hI.entry.2
      · refine hT.1 a' ?_
        by_cases ha' : (a' : ℕ) ≤ q
        · rw [hsucc a' ha'] at ha; exact ha
        · omega
    · rcases Fin.eq_self_or_eq_succAbove q.castSucc.succ b with rfl | ⟨b', rfl⟩
      · exact hPW' _ hI.entry.2
      · obtain rfl : a = j.castSucc := Fin.ext (by simp; omega)
        have hjb : j ≤ b' := by
          rw [← (Fin.strictMono_succAbove q.castSucc.succ).le_iff_le, hsucc j hjq]
          exact hab
        rw [← NerveChain.map_arrow z (hsucc j hjq) rfl
          (homOfLE ((Fin.strictMono_succAbove _).monotone hjb))]
        refine hT.2 j b' hjb hj ?_ hl hr
        by_cases hb' : (b' : ℕ) ≤ q
        · rw [hsucc b' hb'] at hb; exact hb
        · omega

end Canon.IsReflectiveCut
