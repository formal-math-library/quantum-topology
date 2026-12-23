import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveInsertion

/-!
# Inner anodyne subcomplexes given by reflections into a cosieve

Some objects of a category form a cosieve, into which the others reflect where they map into it.
An inclusion `S ≤ T` of subcomplexes of the nerve missing only chains which enter the cosieve is
inner anodyne when it does not see the reflection of the last vertex outside and `T` has the
chains with that reflection inserted: the missing chains pair by inserting or omitting it.
-/

open CategoryTheory Simplicial Opposite

universe w

namespace Canon.NerveReflection

open NerveChain
open NerveInsertion (face step_face step_succ)

variable {C : Type w} [Category.{w} C] {P : C → Prop} {r : C → Arrow C} {k : ℕ}

/-- An arrow reflects its source among the marked objects. -/
def IsReflection (P : C → Prop) {y L : C} (η : y ⟶ L) : Prop :=
  P L ∧ ∀ z, P z → Function.Bijective fun g : L ⟶ z ↦ η ≫ g

/-- The step by which a chain enters the marked objects. -/
def IsEntry (P : C → Prop) (x : ComposableArrows C k) (p : Fin k) : Prop :=
  ¬ P (x.obj p.castSucc) ∧ P (x.obj p.succ)

/-- A chain whose vertex after the entry is the reflection. -/
structure IsInserted (P : C → Prop) (r : C → Arrow C) (y : ComposableArrows C (k + 1))
    (p : Fin k) : Prop where
  entry : IsEntry P y p.castSucc
  step : step y p.castSucc = r (y.obj p.castSucc.castSucc)

/-- The conditions on the marked objects, the reflections `r` into them and the subcomplexes. -/
structure Data (P : C → Prop) (r : C → Arrow C) (S T : (nerve C).Subcomplex) : Prop where
  mem_of_hom : ∀ {y z : C}, (y ⟶ z) → P y → P z
  exists_reflection : ∀ {y z : C}, ¬ P y → P z → (y ⟶ z) →
    ∃ (L : C) (η : y ⟶ L), IsReflection P η ∧ r y = Arrow.mk η
  exists_entry : ∀ (k : ℕ) (x : (nerve C) _⦋k⦌), x ∈ (nerve C).nonDegenerate k → x ∈ T.obj _ →
    x ∉ S.obj _ → ∃ p : Fin k, IsEntry P x p
  entry_lt : ∀ (k : ℕ) (x : (nerve C) _⦋k⦌) (p : Fin k), x ∈ (nerve C).nonDegenerate k →
    x ∈ T.obj _ → x ∉ S.obj _ → IsEntry P x p →
    NerveChain.step x p = r (x.obj p.castSucc) → (p : ℕ) + 1 < k
  omit_notMem : ∀ (k : ℕ) (x : (nerve C) _⦋k + 1⦌) (p : Fin k),
    x ∈ (nerve C).nonDegenerate (k + 1) → x ∈ T.obj _ → x ∉ S.obj _ → IsInserted P r x p →
      (nerve C).δ p.castSucc.succ x ∉ S.obj _
  insert_mem : ∀ (k : ℕ) (x : (nerve C) _⦋k + 1⦌) (p : Fin k),
    x ∈ (nerve C).nonDegenerate (k + 1) → IsInserted P r x p →
    (face x p : (nerve C) _⦋k⦌) ∈ T.obj _ → (face x p : (nerve C) _⦋k⦌) ∉ S.obj _ → x ∈ T.obj _

variable {S T : (nerve C).Subcomplex} (hD : Data P r S T)

include hD in
/-- A chain enters the marked objects only once. -/
theorem IsEntry.unique {x : ComposableArrows C k} {p q : Fin k} (hp : IsEntry P x p)
    (hq : IsEntry P x q) : p = q := by
  have key : ∀ {p q : Fin k}, IsEntry P x p → IsEntry P x q → ¬ p < q := fun {p q} hp hq h ↦
    hq.1 (hD.mem_of_hom (x.map (homOfLE (Fin.succ_le_castSucc_iff.2 h))) hp.2)
  exact le_antisymm (not_lt.1 (key hq hp)) (not_lt.1 (key hp hq))

theorem face_obj_castSucc (y : ComposableArrows C (k + 1)) (p : Fin k) :
    (face y p).obj p.castSucc = y.obj p.castSucc.castSucc :=
  congrArg y.obj (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp)))

theorem face_obj_succ (y : ComposableArrows C (k + 1)) (p : Fin k) :
    (face y p).obj p.succ = y.obj p.succ.succ :=
  congrArg y.obj (Fin.succAbove_of_le_castSucc _ _ (by simp))

/-- Arrows out of a reflection into marked objects are known by their composites with it. -/
theorem eq_of_comp_eq {y₀ L : C} {η : y₀ ⟶ L} (hη : IsReflection P η) {a b c a' b' c' : C}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : Arrow.mk f = Arrow.mk η)
    (hf' : Arrow.mk f' = Arrow.mk η) (h : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g')) (hc : P c) :
    Arrow.mk g = Arrow.mk g' := by
  obtain rfl : a = y₀ := congrArg (·.left) hf
  obtain rfl : b = L := congrArg (·.right) hf
  obtain rfl : a' = a := congrArg (·.left) hf'
  obtain rfl : b' = b := congrArg (·.right) hf'
  obtain rfl : f = η := by simpa using Arrow.mk_injective _ _ hf
  obtain rfl : f' = f := by simpa using Arrow.mk_injective _ _ hf'
  obtain rfl : c' = c := (congrArg (·.right) h).symm
  rw [(hη.2 c' hc).1 (Arrow.mk_injective _ _ h)]

theorem IsInserted.entry_face (hP : ∀ {a b : C}, (a ⟶ b) → P a → P b)
    {y : ComposableArrows C (k + 1)} {p : Fin k} (h : IsInserted P r y p) :
    IsEntry P (face y p) p := by
  exact ⟨face_obj_castSucc y p ▸ h.entry.1, face_obj_succ y p ▸
    hP (y.map (homOfLE (Fin.castSucc_le_succ p.succ)))
    (Fin.succ_castSucc p ▸ h.entry.2)⟩

include hD in
theorem IsInserted.exists_reflection {y : ComposableArrows C (k + 1)} {p : Fin k}
    (h : IsInserted P r y p) : ∃ (L : C) (η : y.obj p.castSucc.castSucc ⟶ L), IsReflection P η ∧
      Arrow.mk (y.map (homOfLE (Fin.castSucc_le_succ p.castSucc))) = Arrow.mk η := by
  obtain ⟨L, η, hη, e⟩ := hD.exists_reflection h.entry.1 h.entry.2
    (y.map (homOfLE (Fin.castSucc_le_succ _)))
  exact ⟨L, η, hη, h.step.trans e⟩

include hD in
/-- The inserted chain is determined by its face. -/
theorem IsInserted.unique {y y' : ComposableArrows C (k + 1)} {p : Fin k}
    (h : IsInserted P r y p) (h' : IsInserted P r y' p)
    (e : face y p = face y' p) : y = y' := by
  have h₁ : NerveChain.step y p.castSucc = NerveChain.step y' p.castSucc := by
    rw [h.step, h'.step, ← face_obj_castSucc, ← face_obj_castSucc y', e]
  refine ext_insert e h₁ ?_
  obtain ⟨L, η, hη, hL⟩ := h.exists_reflection hD
  rw [step_succ, step_succ]
  refine eq_of_comp_eq hη hL (h₁.symm.trans hL) ?_ ?_
  · rw [← step_face, ← step_face, e]
  · exact face_obj_succ y p ▸ (h.entry_face hD.mem_of_hom).2

include hD in
theorem exists_inserted {x : ComposableArrows C k} {p : Fin k} (h : IsEntry P x p) :
    ∃ y : ComposableArrows C (k + 1), face y p = x ∧ IsInserted P r y p := by
  obtain ⟨L, η, hη, e⟩ := hD.exists_reflection h.1 h.2
    (x.map (homOfLE (Fin.castSucc_le_succ p)))
  obtain ⟨g, hg⟩ := (hη.2 _ h.2).2 (x.map (homOfLE (Fin.castSucc_le_succ p)))
  obtain ⟨y, rfl, h₁, h₂⟩ := exists_insert x p η g hg
  refine ⟨y, rfl, ⟨face_obj_castSucc y p ▸ h.1,
    (congrArg (·.right) h₁ : y.obj p.castSucc.succ = L) ▸ hη.1⟩, ?_⟩
  rw [h₁, ← e, ← face_obj_castSucc y p]

theorem IsInserted.step_ne_id {y : ComposableArrows C (k + 1)} {p : Fin k}
    (h : IsInserted P r y p) :
    NerveChain.step y p.castSucc ≠ Arrow.mk (𝟙 (y.obj p.castSucc.castSucc)) := fun e ↦
  h.entry.1 ((congrArg (·.right) e : y.obj p.castSucc.succ = y.obj p.castSucc.castSucc) ▸
    h.entry.2)

theorem IsInserted.face_mem_nonDegenerate (hP : ∀ {a b : C}, (a ⟶ b) → P a → P b)
    {y : ComposableArrows C (k + 1)} {p : Fin k}
    (h : IsInserted P r y p) (hy : (y : (nerve C) _⦋k + 1⦌) ∈ (nerve C).nonDegenerate (k + 1)) :
    (face y p : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k := by
  rw [mem_nonDegenerate_iff] at hy ⊢
  intro i
  rcases lt_trichotomy (i : ℕ) p with hi | hi | hi
  · rw [face, step_δ_lt y (by simp; omega)]
    refine fun e ↦ hy _ (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) ?_))
    exact congrArg y.obj (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega)))
  · obtain rfl := Fin.ext hi
    intro e
    exact (h.entry_face hP).1 ((congrArg (·.right) e :
      (face y i).obj i.succ = (face y i).obj i.castSucc) ▸
      (h.entry_face hP).2)
  · rw [face, step_δ_ge y (by simp; omega)]
    refine fun e ↦ hy _ (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) ?_))
    exact (congrArg y.obj (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega))).trans
      (congrArg y.obj (Fin.succ_castSucc i))

include hD in
/-- The step of the face is the reflection only if the following step is an identity. -/
theorem IsInserted.step_succ_eq_id {y : ComposableArrows C (k + 1)} {p : Fin k}
    (h : IsInserted P r y p) (e : NerveChain.step (face y p) p =
      r ((face y p).obj p.castSucc)) :
    NerveChain.step y p.succ = Arrow.mk (𝟙 (y.obj p.succ.castSucc)) := by
  rw [face_obj_castSucc, ← h.step, step_face] at e
  obtain ⟨L, η, hη, hL⟩ := h.exists_reflection hD
  rw [step_succ]
  refine (eq_of_comp_eq hη hL hL (g' := 𝟙 (y.obj p.castSucc.succ)) ?_ ?_).trans ?_
  · rw [e]
    simp
  · exact face_obj_succ y p ▸ (h.entry_face hD.mem_of_hom).2
  · rw [Fin.succ_castSucc]

theorem IsInserted.mem_nonDegenerate {y : ComposableArrows C (k + 1)} {p : Fin k}
    (h : IsInserted P r y p)
    (hy : (face y p : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k)
    (hne : NerveChain.step (face y p) p ≠
      r ((face y p).obj p.castSucc)) :
    (y : (nerve C) _⦋k + 1⦌) ∈ (nerve C).nonDegenerate (k + 1) := by
  rw [mem_nonDegenerate_iff] at hy ⊢
  intro i
  rcases lt_trichotomy (i : ℕ) p with hi | hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.castSucc := ⟨⟨i, by omega⟩, rfl⟩
    rw [← step_δ_lt y (p := p.castSucc.succ) (by simp at hi ⊢; omega)]
    refine fun e ↦ hy j (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) ?_))
    exact (congrArg y.obj (Fin.succAbove_of_castSucc_lt _ _
      (Fin.lt_def.2 (by simp at hi ⊢; omega)))).symm
  · obtain rfl : i = p.castSucc := Fin.ext hi
    exact h.step_ne_id
  · by_cases hi' : (i : ℕ) = p + 1
    · obtain rfl : i = p.succ := Fin.ext hi'
      intro e
      refine hne ?_
      rw [face_obj_castSucc, ← h.step, step_face]
      obtain ⟨_, _, e'⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((step_succ y p).symm.trans e)
      refine (Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, ?_, ?_⟩
      · exact (congrArg (·.right) e : y.obj p.succ.succ = y.obj p.succ.castSucc).trans
          (congrArg y.obj (Fin.succ_castSucc p).symm)
      · rw [e']
        simp
    · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.succ := ⟨⟨i - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [← step_δ_ge y (p := p.castSucc.succ) (by simp at hi hi' ⊢; omega)]
      refine fun e ↦ hy j (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) ?_))
      exact (congrArg y.obj (Fin.succ_castSucc j).symm).trans (congrArg y.obj
        (Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp at hi hi' ⊢; omega)))).symm

include hD in
/-- The other faces of an inserted chain which wait for insertions enter earlier. -/
theorem IsInserted.lt_of_face {y : ComposableArrows C (k + 1)} {p q : Fin k}
    (h : IsInserted P r y p) {i : Fin (k + 2)} (hi : i ≠ p.castSucc.succ)
    {z : ComposableArrows C k} (hz : (nerve C).δ i y = z) (hq : IsEntry P z q)
    (hne : NerveChain.step z q ≠ r (z.obj q.castSucc)) : (q : ℕ) < p := by
  subst hz
  have hlo : ∀ l : Fin (k + 1), (l : ℕ) < i →
      ((nerve C).δ i y : ComposableArrows C k).obj l = y.obj l.castSucc := fun l hl ↦
    congrArg y.obj (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using hl)))
  have hi' : (i : ℕ) ≠ p + 1 := fun e ↦ hi (Fin.ext (by simpa using e))
  by_cases hip : (i : ℕ) ≤ p
  · by_contra hqp
    refine hq.1 ?_
    rw [show ((nerve C).δ i y : ComposableArrows C k).obj q.castSucc = y.obj q.castSucc.succ from
      congrArg y.obj (Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega)))]
    exact hD.mem_of_hom (y.map (homOfLE (Fin.le_def.2 (by simp; omega)))) h.entry.2
  · have hp : IsEntry P ((nerve C).δ i y : ComposableArrows C k) p := by
      refine ⟨?_, ?_⟩
      · exact hlo p.castSucc (by simp; omega) ▸ h.entry.1
      · exact hlo p.succ (by simp; omega) ▸ Fin.succ_castSucc p ▸ h.entry.2
    obtain rfl := hq.unique hD hp
    refine absurd ?_ hne
    rw [hlo _ (by simp; omega), ← h.step]
    exact step_δ_lt y (by omega)

/-- A nondegenerate chain in the larger subcomplex, outside the smaller one, which waits for an
insertion. -/
structure Cell (P : C → Prop) (r : C → Arrow C) (S T : (nerve C).Subcomplex) where
  /-- The dimension. -/
  dim : ℕ
  /-- The chain. -/
  chain : (nerve C) _⦋dim⦌
  /-- The step entering the marked objects. -/
  p : Fin dim
  entry : IsEntry P chain p
  nonDegenerate : chain ∈ (nerve C).nonDegenerate dim
  mem : chain ∈ T.obj _
  notMem : chain ∉ S.obj _
  step_ne : NerveChain.step chain p ≠ r (chain.obj p.castSucc)

/-- The inserted chain over a waiting one. -/
noncomputable def Cell.inserted (s : Cell P r S T) : (nerve C) _⦋s.dim + 1⦌ :=
  (exists_inserted hD s.entry).choose

theorem Cell.face_inserted (s : Cell P r S T) : face (s.inserted hD) s.p = s.chain :=
  (exists_inserted hD s.entry).choose_spec.1

theorem Cell.isInserted (s : Cell P r S T) : IsInserted P r (s.inserted hD) s.p :=
  (exists_inserted hD s.entry).choose_spec.2

include hD in
theorem Cell.eq_of_chain {s t : Cell P r S T} (h : SSet.S.mk s.chain =
    SSet.S.mk t.chain) : s = t := by
  obtain ⟨d, x, p, hp, h₁, h₀, h₂, h₃⟩ := s
  obtain ⟨d', x', p', hp', h₁', h₀', h₂', h₃'⟩ := t
  obtain rfl : d = d' := congrArg SSet.S.dim h
  obtain rfl : x = x' := ((SSet.S.ext_iff _ _).1 h :)
  obtain rfl := hp.unique hD hp'
  rfl

include hD in
theorem Cell.inserted_mem (s : Cell P r S T) : s.inserted hD ∈ T.obj _ :=
  hD.insert_mem _ _ s.p ((s.isInserted hD).mem_nonDegenerate
    ((s.face_inserted hD).symm ▸ s.nonDegenerate) ((s.face_inserted hD).symm ▸ s.step_ne))
    (s.isInserted hD) ((s.face_inserted hD).symm ▸ s.mem) ((s.face_inserted hD).symm ▸ s.notMem)

include hD in
/-- The pairing of waiting chains with the inserted ones. -/
noncomputable def pairingCore : (S.preimage T.ι).PairingCore where
  ι := Cell P r S T
  dim s := s.dim
  simplex s := ⟨s.inserted hD, s.inserted_mem hD⟩
  index s := s.p.castSucc.succ
  nonDegenerate₁ s := (SSet.nonDegenerate_iff_of_mono T.ι _).1
    ((s.isInserted hD).mem_nonDegenerate ((s.face_inserted hD).symm ▸ s.nonDegenerate)
      ((s.face_inserted hD).symm ▸ s.step_ne))
  nonDegenerate₂ s := (SSet.nonDegenerate_iff_of_mono T.ι _).1
    (Eq.mpr (congrArg (· ∈ _) (s.face_inserted hD)) s.nonDegenerate)
  notMem₁ s h := s.notMem (s.face_inserted hD ▸ S.map _ h)
  notMem₂ s h := s.notMem (show s.chain ∈ S.obj _ from s.face_inserted hD ▸ h)
  injective_type₁' {s t} h := by
    refine Cell.eq_of_chain hD ?_
    obtain ⟨d, x, p, hp, h₁, h₀, h₂, h₃⟩ := s
    obtain ⟨d', x', p', hp', h₁', h₀', h₂', h₃'⟩ := t
    obtain rfl : d = d' := Nat.succ.inj (congrArg SSet.S.dim h)
    have hI := Cell.isInserted hD ⟨d, x, p, hp, h₁, h₀, h₂, h₃⟩
    have hI' := Cell.isInserted hD ⟨d, x', p', hp', h₁', h₀', h₂', h₃'⟩
    have hy := congrArg Subtype.val ((SSet.S.ext_iff _ _).1 h)
    dsimp only at hy
    rw [← hy] at hI'
    obtain rfl := Fin.castSucc_injective _ (hI.entry.unique hD hI'.entry)
    exact congrArg SSet.S.mk ((Cell.face_inserted hD ⟨d, x, p, hp, h₁, h₀, h₂, h₃⟩).symm.trans
      ((congrArg (face · p) hy).trans
        (Cell.face_inserted hD ⟨d, x', p, hp', h₁', h₀', h₂', h₃'⟩)))
  injective_type₂' {s t} h := by
    refine Cell.eq_of_chain hD ?_
    have := congrArg (fun z : (T : SSet).S ↦ SSet.S.mk (z.simplex.val)) h
    rwa [← s.face_inserted hD, ← t.face_inserted hD]
  type₁_ne_type₂' s t h := by
    have h' := congrArg (fun z : (T : SSet).S ↦ SSet.S.mk (z.simplex.val)) h
    obtain ⟨d, x, p, hp, h₁, h₀, h₂, h₃⟩ := t
    obtain rfl : s.dim + 1 = d := congrArg SSet.S.dim h'
    have hy : s.inserted hD = x := ((SSet.S.ext_iff _ _).1 h').trans (Cell.face_inserted hD _)
    subst hy
    obtain rfl := hp.unique hD (s.isInserted hD).entry
    exact h₃ (s.isInserted hD).step
  surjective' x := by
    obtain ⟨k, ⟨x, hxT⟩, hx, hx', rfl⟩ := x.mk_surjective
    replace hx : x ∈ (nerve C).nonDegenerate k := (SSet.nonDegenerate_iff_of_mono T.ι _).2 hx
    obtain ⟨p, hp⟩ := hD.exists_entry k x hx hxT hx'
    by_cases he : step x p = r (x.obj p.castSucc)
    · obtain _ | k := k
      · exact p.elim0
      obtain ⟨q, rfl⟩ : ∃ q : Fin k, p = q.castSucc :=
        ⟨⟨p, by have := hD.entry_lt _ x p hx hxT hx' hp he; omega⟩, rfl⟩
      have hI : IsInserted P r x q := ⟨hp, he⟩
      let s : Cell P r S T := ⟨k, face x q, q, hI.entry_face hD.mem_of_hom,
          hI.face_mem_nonDegenerate hD.mem_of_hom hx,
        T.map _ hxT, hD.omit_notMem k x q hx hxT hx' hI, fun e ↦
          (mem_nonDegenerate_iff.1 hx) _ (hI.step_succ_eq_id hD e)⟩
      refine ⟨s, Or.inl ?_⟩
      exact congrArg SSet.S.mk (Subtype.ext
        (hI.unique hD (Cell.isInserted hD s) (Cell.face_inserted hD s).symm))
    · exact ⟨⟨k, x, p, hp, hx, hxT, hx', he⟩, Or.inr (congrArg SSet.S.mk (Subtype.ext
        (Cell.face_inserted hD ⟨k, x, p, hp, hx, hxT, hx', he⟩).symm))⟩

include hD in
theorem pairingCore_isProper : (pairingCore hD).IsProper where
  isUniquelyCodimOneFace s := by
    refine (SSet.S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.p.castSucc.succ, rfl, fun i hi ↦ ?_⟩
    by_contra hne
    exact lt_irrefl _ ((s.isInserted hD).lt_of_face hD hne
      ((congrArg Subtype.val hi).trans (s.face_inserted hD)) s.entry s.step_ne)

include hD in
theorem pairingCore_isRegular : (pairingCore hD).IsRegular := by
  have := pairingCore_isProper hD
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular (α := ℕ)
    { rank := fun s : Cell P r S T ↦ (s.p : ℕ)
      lt := fun {s t} hst hd ↦ ?_ }
  obtain ⟨hne, hlt⟩ := hst
  obtain ⟨f, hf, hfs⟩ := SSet.N.le_iff_exists_mono.1 hlt.le
  obtain ⟨d, x, p, hp, h₁, h₀, h₂, h₃⟩ := s
  obtain rfl : d = t.dim := hd
  change (⦋t.dim⦌ ⟶ ⦋t.dim + 1⦌) at f
  have : Mono (show ⦋t.dim⦌ ⟶ ⦋t.dim + 1⦌ from f) := hf
  obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono f
  have hx : (nerve C).δ i (t.inserted hD) = x :=
    (congrArg Subtype.val hfs).trans (Cell.face_inserted hD _)
  refine (t.isInserted hD).lt_of_face hD ?_ hx hp h₃
  rintro rfl
  exact hne (Cell.eq_of_chain hD (congrArg SSet.S.mk (hx.symm.trans (t.face_inserted hD))))

include hD in
/-- An inclusion of subcomplexes missing only chains which pair by reflection is inner anodyne. -/
theorem innerAnodyneExtensions_ι : SSet.innerAnodyneExtensions (S.preimage T.ι).ι := by
  have := pairingCore_isRegular hD
  have : (pairingCore hD).IsInner :=
    { ne_zero := fun s ↦ Fin.succ_ne_zero s.p.castSucc
      ne_last := fun (s : Cell P r S T) (h : (s.p.castSucc.succ : Fin (s.dim + 2)) = Fin.last _) ↦
        s.p.isLt.ne (Nat.succ.inj (congrArg Fin.val h)) }
  exact (pairingCore hD).pairing.innerAnodyneExtensions

end Canon.NerveReflection
