import Canon.Other.Proofs.Lemmas.LinearAlgebra.QuantumTerm
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandStep

/-!
# Paths of forks with affine colours

A row of bundles along a path of colours is a product of forks. When the colours are affine in the
points of a lattice, moves of the row expand in such products, with quantum terms as coefficients
that are uniform in the algebra, in the parameter and in the point. An expansion of a part of the
path is one of the whole path, and expansions compose.

## Main definitions

* `Canon.StrandPoint`: an algebra with a shift, a parameter and a point of the lattice;
* `Canon.ForkLabel`, `Canon.ForkLabel.IsPath`, `Canon.StrandPoint.pathElement`;
* `Canon.StrandPoint.Expands`, `Canon.StrandPoint.Splits`: uniform expansions of a move of a row
  and of a row itself.

## Main results

* `Canon.StrandPoint.Expands.comp`, `Canon.StrandPoint.Expands.lift`
-/

noncomputable section

namespace Canon

/-- The arguments `x`, `y`, `z` of a fork as affine forms. -/
structure ForkLabel (ι : Type*) where
  /-- The strands from below to the left bundle. -/
  x : AffineForm ι
  /-- The arcs between the bundles. -/
  y : AffineForm ι
  /-- The strands from below to the right bundle. -/
  z : AffineForm ι

namespace ForkLabel

variable {ι : Type*}

/-- The right bundle and the linear part of the colour below. -/
def slot (T : ForkLabel ι) : AffineForm ι × (ι → ℤ) := (T.y + T.z, (T.x + T.z).2)

/-- The forks continue a path from the colour `p`. -/
def IsPath : AffineForm ι → List (ForkLabel ι) → Prop
  | _, [] => True
  | p, T :: l => T.x + T.y = p ∧ IsPath (T.x + T.z) l

/-- The last colour of a path from `p`. -/
def pathEnd : AffineForm ι → List (ForkLabel ι) → AffineForm ι
  | p, [] => p
  | _, T :: l => pathEnd (T.x + T.z) l

theorem isPath_append : ∀ {p : AffineForm ι} {l l' : List (ForkLabel ι)},
    IsPath p (l ++ l') ↔ IsPath p l ∧ IsPath (pathEnd p l) l'
  | _, [], _ => by simp [IsPath, pathEnd]
  | p, T :: l, l' => by simp [IsPath, pathEnd, isPath_append, and_assoc]

theorem pathEnd_append : ∀ {p : AffineForm ι} {l l' : List (ForkLabel ι)},
    pathEnd p (l ++ l') = pathEnd (pathEnd p l) l'
  | _, [], _ => rfl
  | _, T :: l, _ => pathEnd_append (l := l) (p := T.x + T.z)

/-- The linear part of the last colour of slots from the linear part `a`. -/
def slotEnd : (ι → ℤ) → List (AffineForm ι × (ι → ℤ)) → (ι → ℤ)
  | a, [] => a
  | _, s :: l => slotEnd s.2 l

theorem slotEnd_map_slot : ∀ (p : AffineForm ι) (l : List (ForkLabel ι)),
    slotEnd p.2 (l.map slot) = (pathEnd p l).2
  | _, [] => rfl
  | _, T :: l => slotEnd_map_slot (T.x + T.z) l

end ForkLabel

/-- An algebra with a shift at a parameter whose quantum integers below `r` do not vanish, and a
point of the lattice. -/
structure StrandPoint (ι : Type*) where
  /-- The field. -/
  K : Type
  [field : Field K]
  /-- The parameter. -/
  A : Kˣ
  /-- The value of a loop. -/
  δ : K
  /-- The algebra. -/
  R : Type
  [ring : Ring R]
  [algebra : Algebra K R]
  /-- The shift, cup and cap. -/
  S : StrandShift δ R
  /-- The bound of the colours. -/
  r : ℕ
  hδ : δ = -qInt (A ^ 2) 2
  hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0
  /-- The point. -/
  σ : ι → ℤ

namespace StrandPoint

open ForkLabel

instance {ι : Type*} (P : StrandPoint ι) : Field P.K := P.field

instance {ι : Type*} (P : StrandPoint ι) : Ring P.R := P.ring

instance {ι : Type*} (P : StrandPoint ι) : Algebra P.K P.R := P.algebra

variable {ι : Type*} [Fintype ι] (P : StrandPoint ι)

/-- The natural number which is the value of a form. -/
def natValue (f : AffineForm ι) : ℕ := (AffineForm.eval P.σ f).toNat

/-- A form is a constant which is a natural number, or is at least `w` at the point. -/
def IsAbove (w : ℕ) (f : AffineForm ι) : Prop :=
  (f.2 = 0 ∧ 0 ≤ f.1) ∨ (w : ℤ) ≤ AffineForm.eval P.σ f

/-- The fork is `w` inside the colours below `r`. -/
def IsInside (w : ℕ) (T : ForkLabel ι) : Prop :=
  P.IsAbove w T.x ∧ P.IsAbove w T.y ∧ P.IsAbove w T.z ∧
    AffineForm.eval P.σ (T.x + T.y + T.z) + w ≤ P.r

/-- The fork of a label. -/
def forkElement (T : ForkLabel ι) : P.R :=
  P.S.fork (P.A ^ 2) (P.natValue T.x) (P.natValue T.y) (P.natValue T.z)

/-- The product of the forks of a path. -/
def pathElement : List (ForkLabel ι) → P.R
  | [] => 1
  | T :: l => P.forkElement T * pathElement l

theorem pathElement_append : ∀ l l' : List (ForkLabel ι),
    P.pathElement (l ++ l') = P.pathElement l * P.pathElement l'
  | [], l' => (one_mul _).symm
  | T :: l, l' => by
    rw [List.cons_append, pathElement, pathElement, pathElement_append l l', mul_assoc]

/-- The number of strands of the bundles of some slots. -/
def slotWidth (l : List (AffineForm ι × (ι → ℤ))) : ℕ := (l.map fun s => P.natValue s.1).sum

theorem slotWidth_append (l l' : List (AffineForm ι × (ι → ℤ))) :
    P.slotWidth (l ++ l') = P.slotWidth l + P.slotWidth l' := by
  simp [slotWidth]

variable {P}

theorem IsAbove.nonneg {w : ℕ} {f : AffineForm ι} (h : P.IsAbove w f) :
    0 ≤ AffineForm.eval P.σ f := by
  rcases h with ⟨h₂, h₁⟩ | h
  · simpa [AffineForm.eval_apply, h₂] using h₁
  · omega

theorem IsAbove.natValue_cast {w : ℕ} {f : AffineForm ι} (h : P.IsAbove w f) :
    (P.natValue f : ℤ) = AffineForm.eval P.σ f := Int.toNat_of_nonneg h.nonneg

theorem natValue_add {w : ℕ} {f g : AffineForm ι} (hf : P.IsAbove w f) (hg : P.IsAbove w g) :
    P.natValue (f + g) = P.natValue f + P.natValue g := by
  have := hf.nonneg; have := hg.nonneg
  simp only [natValue, map_add]; omega

theorem IsInside.sum_add_le {w : ℕ} {T : ForkLabel ι} (h : P.IsInside w T) :
    P.natValue T.x + P.natValue T.y + P.natValue T.z + w ≤ P.r := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  have := hx.natValue_cast; have := hy.natValue_cast; have := hz.natValue_cast
  simp only [map_add] at hs
  omega

theorem IsAbove.mono {w w' : ℕ} (hw : w' ≤ w) {f : AffineForm ι} (h : P.IsAbove w f) :
    P.IsAbove w' f := h.imp id fun h => le_trans (by exact_mod_cast hw) h

theorem IsInside.mono {w w' : ℕ} (hw : w' ≤ w) {T : ForkLabel ι} (h : P.IsInside w T) :
    P.IsInside w' T := by
  obtain ⟨hx, hy, hz, hs⟩ := h
  exact ⟨hx.mono hw, hy.mono hw, hz.mono hw, by omega⟩

/-- The slots of a path inside have non-negative bundles. -/
theorem eval_slot_nonneg {w : ℕ} {st : List (ForkLabel ι)} (h : ∀ T ∈ st, P.IsInside w T) :
    ∀ s ∈ st.map slot, 0 ≤ AffineForm.eval P.σ s.1 := fun s hs => by
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hs
  obtain ⟨-, hy, hz, -⟩ := h T hT
  have := hy.nonneg; have := hz.nonneg
  simp only [slot, map_add]; omega

/-- A path of forks is a morphism from its last colour to its first colour and its bundles. -/
theorem isHom_pathElement {w : ℕ} : ∀ {p : AffineForm ι} {st : List (ForkLabel ι)},
    IsPath p st → (∀ T ∈ st, P.IsInside w T) →
      P.S.IsHom (P.natValue (pathEnd p st)) (P.natValue p + P.slotWidth (st.map slot))
        (P.pathElement st)
  | p, [], _, _ => by
    simp only [pathElement, pathEnd, List.map_nil, slotWidth, List.sum_nil, add_zero]
    exact StrandShift.IsHom.one
  | p, T :: st, ⟨hp, hst⟩, h => by
    obtain ⟨hx, hy, hz, -⟩ := h T (List.mem_cons_self ..)
    have ih := isHom_pathElement hst fun U hU => h U (List.mem_cons_of_mem _ hU)
    have hf := (P.S.isHom_fork (q := P.A ^ 2) (natValue_add hx hy).symm (natValue_add hy hz).symm
      (natValue_add hx hz).symm).stable (P.slotWidth (st.map slot))
    have e : P.natValue p + P.slotWidth ((T :: st).map slot) =
        P.natValue (T.x + T.y) + P.natValue (T.y + T.z) + P.slotWidth (st.map slot) := by
      simp [slotWidth, slot, hp, add_assoc]
    rw [pathElement, pathEnd, e]
    exact hf.mul ih

/-- An operator behind a part of a path passes through it. -/
theorem sh_mul_pathElement {w : ℕ} {p : AffineForm ι} {st : List (ForkLabel ι)} (hp : IsPath p st)
    (h : ∀ T ∈ st, P.IsInside w T) (f : P.R) :
    P.S.sh (P.natValue p + P.slotWidth (st.map slot)) f * P.pathElement st =
      P.pathElement st * P.S.sh (P.natValue (pathEnd p st)) f :=
  (isHom_pathElement hp h f).symm

variable (ι) in
/-- A term and a path. -/
abbrev PathTerm := QuantumTerm ι × List (ForkLabel ι)

variable (P) in
/-- The value of a combination of paths. -/
def combination (L : List (PathTerm ι)) : P.R :=
  (L.map fun u => u.1.eval P.A P.σ • P.pathElement u.2).sum

/-- The paths of a combination have the slots `l` and the ends of `st`. -/
def HasShape (l : List (AffineForm ι × (ι → ℤ))) (p : AffineForm ι) (st : List (ForkLabel ι))
    (L : List (PathTerm ι)) : Prop :=
  ∀ u ∈ L, IsPath p u.2 ∧ u.2.map slot = l ∧ pathEnd p u.2 = pathEnd p st

variable (P) in
/-- The terms are regular and the paths are `w` inside. -/
def IsRegular (w : ℕ) (L : List (PathTerm ι)) : Prop :=
  ∀ u ∈ L, u.1.IsRegularAt P.r P.σ ∧ ∀ T ∈ u.2, P.IsInside w T

/-- Behind the first colour, the operator `m` takes a path with the slots `l`, from a colour with
linear part `a`, to a combination of paths with the slots `l'`, losing `k` of the margin. -/
def Expands (k : ℕ) (a : ι → ℤ) (l l' : List (AffineForm ι × (ι → ℤ)))
    (m : ∀ P : StrandPoint ι, P.R) : Prop :=
  ∀ p : AffineForm ι, p.2 = a → ∀ st, IsPath p st → st.map slot = l →
    ∃ L, HasShape l' p st L ∧ ∀ (P : StrandPoint ι) (w : ℕ),
      (∀ T ∈ st, P.IsInside (w + k) T) →
        P.IsRegular w L ∧ P.S.sh (P.natValue p) (m P) * P.pathElement st = P.combination L

theorem Expands.one (a : ι → ℤ) (l : List (AffineForm ι × (ι → ℤ))) :
    Expands 0 a l l fun _ => 1 := fun p _ st hst hl =>
  ⟨[(⟨1, 0, [], []⟩, st)], by simp [HasShape, hst, hl], fun P w h =>
    ⟨by simpa [IsRegular, QuantumTerm.IsRegularAt] using h,
      by simp [combination, QuantumTerm.eval, QuantumTerm.qProduct]⟩⟩

theorem Expands.congr {k : ℕ} {a : ι → ℤ} {l l' : List (AffineForm ι × (ι → ℤ))}
    {m m' : ∀ P : StrandPoint ι, P.R} (h : Expands k a l l' m)
    (he : ∀ P : StrandPoint ι, (∀ s ∈ l, 0 ≤ AffineForm.eval P.σ s.1) → m' P = m P) :
    Expands k a l l' m' := fun p hp st hst hl => by
  obtain ⟨L, hs, hv⟩ := h p hp st hst hl
  refine ⟨L, hs, fun P w hw => ?_⟩
  rw [he P (hl ▸ eval_slot_nonneg hw)]
  exact hv P w hw

theorem Expands.comp {k k' : ℕ} {a : ι → ℤ} {l l' l'' : List (AffineForm ι × (ι → ℤ))}
    {m m' : ∀ P : StrandPoint ι, P.R} (h : Expands k a l l' m) (h' : Expands k' a l' l'' m') :
    Expands (k' + k) a l l'' fun P => m' P * m P := by
  intro p hp st hst hl
  obtain ⟨L, hs, hv⟩ := h p hp st hst hl
  choose g hg hg' using fun u : {u // u ∈ L} => h' p hp u.1.2 (hs u.1 u.2).1 (hs u.1 u.2).2.1
  refine ⟨L.attach.flatMap fun u => (g u).map fun v => (v.1 * u.1.1, v.2), ?_, fun P w hw => ?_⟩
  · intro x hx
    obtain ⟨u, -, v, hv₁, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hx
    obtain ⟨h₁, h₂, h₃⟩ := hg u v hv₁
    exact ⟨h₁, h₂, h₃.trans (hs u.1 u.2).2.2⟩
  · obtain ⟨hr, he⟩ := hv P (w + k') (by simpa [add_assoc] using hw)
    have hu := fun u : {u // u ∈ L} => hg' u P w (hr u.1 u.2).2
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨u, -, v, hv₁, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hx
      exact ⟨((hu u).1 v hv₁).1.mul (hr u.1 u.2).1, ((hu u).1 v hv₁).2⟩
    · rw [map_mul, mul_assoc, he, combination, combination, ← List.sum_map_mul_left,
        List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      conv_lhs => rw [← L.attach_map_subtype_val, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
      simp only [Function.comp_apply, List.map_map, mul_smul_comm, (hu u).2, combination,
        List.smul_sum]
      exact congrArg List.sum (List.map_congr_left fun v _ => by
        simp [QuantumTerm.eval_mul, smul_smul, mul_comm])

theorem Expands.lift {k : ℕ} {a : ι → ℤ} {l l' : List (AffineForm ι × (ι → ℤ))}
    {m : ∀ P : StrandPoint ι, P.R} (pre post : List (AffineForm ι × (ι → ℤ)))
    (h : Expands k (slotEnd a pre) l l' m) :
    Expands k a (pre ++ l ++ post) (pre ++ l' ++ post) fun P => P.S.sh (P.slotWidth pre) (m P) := by
  intro p hp st hst hl
  obtain ⟨st₁₂, st₃, rfl, hl₁₂, hl₃⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨st₁, st₂, rfl, hl₁, hl₂⟩ := List.map_eq_append_iff.1 hl₁₂
  simp only [isPath_append, pathEnd_append] at hst
  obtain ⟨⟨hst₁, hst₂⟩, hst₃⟩ := hst
  obtain ⟨L, hs, hv⟩ := h (pathEnd p st₁) (by rw [← slotEnd_map_slot, hp, hl₁]) st₂ hst₂ hl₂
  refine ⟨L.map fun u => (u.1, st₁ ++ u.2 ++ st₃), ?_, fun P w hw => ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h₁, h₂, h₃⟩ := hs u hu
    simp only [isPath_append, pathEnd_append, List.map_append, h₂, h₃, hl₁, hl₃]
    exact ⟨⟨⟨hst₁, h₁⟩, hst₃⟩, trivial, trivial⟩
  · have hw₁ : ∀ T ∈ st₁, P.IsInside (w + k) T := fun T hT => hw T (by simp [hT])
    obtain ⟨hr, he⟩ := hv P w fun T hT => hw T (by simp [hT])
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      refine ⟨(hr u hu).1, fun T hT => ?_⟩
      simp only [List.mem_append] at hT
      rcases hT with (hT | hT) | hT
      · exact (hw₁ T hT).mono (by omega)
      · exact (hr u hu).2 T hT
      · exact (hw T (by simp [hT])).mono (by omega)
    · simp only [pathElement_append, combination, List.map_map, Function.comp_def,
        P.S.sh_sh (rfl : P.natValue p + P.slotWidth pre = _), ← mul_assoc]
      rw [← hl₁, sh_mul_pathElement hst₁ hw₁, mul_assoc (P.pathElement st₁), he, combination,
        ← List.sum_map_mul_left, ← List.sum_map_mul_right]
      simp only [mul_smul_comm, smul_mul_assoc]

/-- A path with the slots `l`, from a colour with linear part `a`, is a combination of paths with
the slots `l₁` and, behind the first colour, `m` times one of paths with the slots `l₂`, losing
`k` of the margin. -/
def Splits (k : ℕ) (a : ι → ℤ) (l l₁ l₂ : List (AffineForm ι × (ι → ℤ)))
    (m : ∀ P : StrandPoint ι, P.R) : Prop :=
  ∀ p : AffineForm ι, p.2 = a → ∀ st, IsPath p st → st.map slot = l →
    ∃ L₁ L₂, HasShape l₁ p st L₁ ∧ HasShape l₂ p st L₂ ∧ ∀ (P : StrandPoint ι) (w : ℕ),
      (∀ T ∈ st, P.IsInside (w + k) T) → P.IsRegular w L₁ ∧ P.IsRegular w L₂ ∧
        P.pathElement st = P.combination L₁ + P.S.sh (P.natValue p) (m P) * P.combination L₂

theorem Splits.lift {k : ℕ} {a : ι → ℤ} {l l₁ l₂ : List (AffineForm ι × (ι → ℤ))}
    {m : ∀ P : StrandPoint ι, P.R} (pre post : List (AffineForm ι × (ι → ℤ)))
    (h : Splits k (slotEnd a pre) l l₁ l₂ m) :
    Splits k a (pre ++ l ++ post) (pre ++ l₁ ++ post) (pre ++ l₂ ++ post)
      fun P => P.S.sh (P.slotWidth pre) (m P) := by
  intro p hp st hst hl
  obtain ⟨st₁₂, st₃, rfl, hl₁₂, hl₃⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨st₁, st₂, rfl, hl₁, hl₂⟩ := List.map_eq_append_iff.1 hl₁₂
  simp only [isPath_append, pathEnd_append] at hst
  obtain ⟨⟨hst₁, hst₂⟩, hst₃⟩ := hst
  obtain ⟨L₁, L₂, hs₁, hs₂, hv⟩ :=
    h (pathEnd p st₁) (by rw [← slotEnd_map_slot, hp, hl₁]) st₂ hst₂ hl₂
  refine ⟨L₁.map fun u => (u.1, st₁ ++ u.2 ++ st₃), L₂.map fun u => (u.1, st₁ ++ u.2 ++ st₃),
    ?_, ?_, fun P w hw => ?_⟩
  iterate 2
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h₁, h₂, h₃⟩ := by first | exact hs₁ u hu | exact hs₂ u hu
      simp only [isPath_append, pathEnd_append, List.map_append, h₂, h₃, hl₁, hl₃]
      exact ⟨⟨⟨hst₁, h₁⟩, hst₃⟩, trivial, trivial⟩
  have hw₁ : ∀ T ∈ st₁, P.IsInside (w + k) T := fun T hT => hw T (by simp [hT])
  obtain ⟨hr₁, hr₂, he⟩ := hv P w fun T hT => hw T (by simp [hT])
  have hr : ∀ {L : List (PathTerm ι)}, P.IsRegular w L →
      P.IsRegular w (L.map fun u => (u.1, st₁ ++ u.2 ++ st₃)) := fun {L} hr x hx => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    refine ⟨(hr u hu).1, fun T hT => ?_⟩
    simp only [List.mem_append] at hT
    rcases hT with (hT | hT) | hT
    · exact (hw₁ T hT).mono (by omega)
    · exact (hr u hu).2 T hT
    · exact (hw T (by simp [hT])).mono (by omega)
  have hc : ∀ L : List (PathTerm ι), P.combination (L.map fun u => (u.1, st₁ ++ u.2 ++ st₃)) =
      P.pathElement st₁ * P.combination L * P.pathElement st₃ := fun L => by
    simp [combination, pathElement_append, List.map_map, Function.comp_def,
      ← List.sum_map_mul_left, ← List.sum_map_mul_right, mul_assoc]
  refine ⟨hr hr₁, hr hr₂, ?_⟩
  simp only [pathElement_append, hc, he, P.S.sh_sh (rfl : P.natValue p + P.slotWidth pre = _)]
  rw [← hl₁, mul_add, add_mul, ← mul_assoc, ← mul_assoc _ (P.pathElement st₁ * _),
    ← mul_assoc _ (P.pathElement st₁), sh_mul_pathElement hst₁ hw₁]

end StrandPoint

end Canon

end
