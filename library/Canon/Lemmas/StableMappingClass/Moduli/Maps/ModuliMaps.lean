/-
Relabelling and the two gluing maps of moduli spaces of stable curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingContinuity
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Presentation

/-!
# Relabelling, separating and non-separating gluing

The gluing maps along the three basic patterns, and the presentations of their values.

## Main definitions

* `relabelMap`, `glueSepMap`, `glueNonsepMap`.

## Main results

* `relabelMap_eq`, `glueSepMap_eq`, `glueNonsepMap_eq`: they glue curves.
* `exists_presented_relabelMap`, `exists_presented_glueSepMap`,
  `exists_presented_glueNonsepMap`: presentations of their values.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g' g₁ n₁ g₂ n₂ : ℕ}

/-- The pattern of a relabelling. -/
theorem isGluingPattern_relabel (g : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsGluingPattern (ι := Unit) (fun _ => g) (fun _ => n) g n ∅
      fun j => (⟨(), σ.symm j⟩ : Σ _ : Unit, Fin n) where
  nonempty := ⟨()⟩
  injective_leg := fun _ _ h => σ.symm.injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  not_isDiag := fun _ h => h.elim
  disjoint := fun _ h => h.elim
  leg_notMem := fun _ _ h => h.elim
  covers := fun ⟨_, a⟩ => Or.inl ⟨σ a, Sigma.ext rfl (heq_of_eq (σ.symm_apply_apply a))⟩
  connected := fun v w => Subsingleton.elim v w ▸ Relation.EqvGen.refl v
  genus_eq := by simp

/-- **Relabelling**: the mark with label `i` gets the label `σ i`. -/
def relabelMap (g : ℕ) (σ : Equiv.Perm (Fin n)) :
    C(StableNodalCurve.Moduli g n, StableNodalCurve.Moduli g n) :=
  (glueMap (isGluingPattern_relabel g σ)).comp
    ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩

/-- Relabelling glues one curve along nothing. -/
theorem relabelMap_eq {σ : Equiv.Perm (Fin n)} {C D : StableNodalCurve g n}
    (h : D.IsGluing (ι := Unit) (fun _ => C) ∅ fun j => ⟨(), σ.symm j⟩) :
    relabelMap g σ (.mk C) = .mk D :=
  glueMap_eq (isGluingPattern_relabel g σ) h

/-- The labels of a separating gluing, those of the first curve first. -/
abbrev sepLeg (ns : Bool → ℕ) (h' : ns false + ns true = n) (j : Fin n) :
    Σ b, Fin (ns b + 1) :=
  Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
    (finSumFinEquiv.symm (Fin.cast h'.symm j))

/-- The pattern of a separating gluing. -/
theorem isGluingPattern_sep (gs ns : Bool → ℕ) (h : gs false + gs true = g)
    (h' : ns false + ns true = n) :
    IsGluingPattern gs (fun b => ns b + 1) g n
      {s((⟨false, Fin.last _⟩ : Σ b, Fin (ns b + 1)), ⟨true, Fin.last _⟩)} (sepLeg ns h') where
  nonempty := ⟨false⟩
  injective_leg := by
    have : Injective (Sum.elim
        (fun a : Fin (ns false) => (⟨false, a.castSucc⟩ : Σ b, Fin (ns b + 1)))
        fun b : Fin (ns true) => ⟨true, b.castSucc⟩) :=
      Injective.sumElim (fun _ _ h => Fin.castSucc_injective _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
        (fun _ _ h => Fin.castSucc_injective _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
        fun _ _ h => Bool.false_ne_true (congrArg Sigma.fst h)
    exact this.comp (finSumFinEquiv.symm.injective.comp (finCongr h'.symm).injective)
  not_isDiag := by
    rintro z rfl
    rw [Sym2.mk_isDiag_iff]
    exact fun h => Bool.false_ne_true (congrArg Sigma.fst h)
  disjoint := by
    rintro z rfl z' rfl _ _ _
    rfl
  leg_notMem j z hz := by
    rw [mem_singleton_iff] at hz
    subst hz
    rw [sepLeg, Sym2.mem_iff]
    generalize finSumFinEquiv.symm (Fin.cast h'.symm j) = s
    rcases s with a | b <;> rintro (h | h)
    · exact (Fin.castSucc_lt_last a).ne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · exact Bool.false_ne_true (congrArg Sigma.fst h)
    · exact Bool.false_ne_true (congrArg Sigma.fst h).symm
    · exact (Fin.castSucc_lt_last b).ne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  covers := by
    rintro ⟨v, a⟩
    induction a using Fin.lastCases with
    | last => exact Or.inr ⟨_, rfl, by cases v <;> simp⟩
    | cast a =>
      cases v
      · exact Or.inl ⟨Fin.cast h' (Fin.castAdd _ a), by simp [sepLeg]⟩
      · exact Or.inl ⟨Fin.cast h' (Fin.natAdd _ a), by simp [sepLeg]⟩
  connected := by
    have h01 : Relation.EqvGen (fun a b => ∃ z ∈ ({s((⟨false, Fin.last _⟩ : Σ b, Fin (ns b + 1)),
        ⟨true, Fin.last _⟩)} : Set (Sym2 (Σ b, Fin (ns b + 1)))),
        ∃ p ∈ z, ∃ q ∈ z, p.1 = a ∧ q.1 = b) false true :=
      .rel _ _ ⟨_, rfl, _, Sym2.mem_mk_left _ _, _, Sym2.mem_mk_right _ _, rfl, rfl⟩
    rintro (_ | _) (_ | _)
    exacts [.refl _, h01, h01.symm, .refl _]
  genus_eq := by simp; omega

/-- **Separating gluing** of the last points of two curves. -/
def glueSepMap (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    C(StableNodalCurve.Moduli g₁ (n₁ + 1) × StableNodalCurve.Moduli g₂ (n₂ + 1),
      StableNodalCurve.Moduli g n) :=
  (glueMap (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) h h')).comp
    ⟨fun p b => Bool.rec
        (motive := fun b => StableNodalCurve.Moduli (cond b g₂ g₁) (cond b n₂ n₁ + 1)) p.1 p.2 b,
      continuous_pi fun b => by cases b; exacts [continuous_fst, continuous_snd]⟩

/-- Separating gluing glues the curves. -/
theorem glueSepMap_eq {gs ns : Bool → ℕ} (h : gs false + gs true = g)
    (h' : ns false + ns true = n) {Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)}
    {C : StableNodalCurve g n}
    (hC : C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)} (sepLeg ns h')) :
    glueSepMap h h' (.mk (Cs false), .mk (Cs true)) = .mk C := by
  obtain ⟨g₁, g₂, rfl⟩ : ∃ a b, gs = fun v => cond v b a :=
    ⟨gs false, gs true, funext fun v => by cases v <;> rfl⟩
  obtain ⟨n₁, n₂, rfl⟩ : ∃ a b, ns = fun v => cond v b a :=
    ⟨ns false, ns true, funext fun v => by cases v <;> rfl⟩
  refine Eq.trans ?_ (glueMap_eq (isGluingPattern_sep _ _ h h') hC)
  exact congrArg (glueMap (isGluingPattern_sep _ _ h h')) (funext fun b => by cases b <;> rfl)

/-- The pattern of a non-separating gluing. -/
theorem isGluingPattern_nonsep (h : g' + 1 = g) :
    IsGluingPattern (ι := Unit) (fun _ => g') (fun _ => n + 2) g n
      {s((⟨(), (Fin.last n).castSucc⟩ : Σ _ : Unit, Fin (n + 2)), ⟨(), Fin.last (n + 1)⟩)}
      fun j => (⟨(), j.castSucc.castSucc⟩ : Σ _ : Unit, Fin (n + 2)) where
  nonempty := ⟨()⟩
  injective_leg := fun i j h => by simpa using h
  not_isDiag := by
    rintro z rfl
    simp [Fin.ext_iff]
  disjoint := by
    rintro z rfl z' rfl _ _ _
    rfl
  leg_notMem j z hz := by
    rw [mem_singleton_iff] at hz
    subst hz
    simp [Fin.ext_iff]
    omega
  covers := by
    rintro ⟨-, a⟩
    induction a using Fin.lastCases with
    | last => exact Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩
    | cast a =>
      induction a using Fin.lastCases with
      | last => exact Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩
      | cast a => exact Or.inl ⟨a, rfl⟩
  connected := fun v w => Subsingleton.elim v w ▸ Relation.EqvGen.refl v
  genus_eq := by simp; omega

/-- **Non-separating gluing** of the last two points of a curve. -/
def glueNonsepMap (h : g' + 1 = g) :
    C(StableNodalCurve.Moduli g' (n + 2), StableNodalCurve.Moduli g n) :=
  (glueMap (isGluingPattern_nonsep h)).comp ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩

/-- Non-separating gluing glues the curve. -/
theorem glueNonsepMap_eq (h : g' + 1 = g) {C₀ : StableNodalCurve g' (n + 2)}
    {C : StableNodalCurve g n}
    (hC : C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      fun j => ⟨(), j.castSucc.castSucc⟩) :
    glueNonsepMap h (.mk C₀) = .mk C :=
  glueMap_eq (isGluingPattern_nonsep h) hC

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A presentation of a relabelled curve. -/
theorem exists_presented_relabelMap {C : StableNodalCurve g n} {P : Set (Sym2 X)}
    {m : Fin n → X} (hC : IsPresented C P m) (σ : Equiv.Perm (Fin n)) :
    ∃ D, relabelMap g σ (.mk C) = .mk D ∧ IsPresented D P fun j => m (σ.symm j) := by
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_relabel g σ) fun _ => C
  refine ⟨D, relabelMap_eq hD, ?_⟩
  simpa using hC.glueOne hD

/-- A presentation of a separating gluing. -/
theorem exists_presented_glueSepMap {A : StableNodalCurve g₁ (n₁ + 1)}
    {B : StableNodalCurve g₂ (n₂ + 1)} {PX : Set (Sym2 X)} {PY : Set (Sym2 Y)}
    {a : Fin (n₁ + 1) → X} {b : Fin (n₂ + 1) → Y} (hA : IsPresented A PX a)
    (hB : IsPresented B PY b) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    ∃ D, glueSepMap h h' (.mk A, .mk B) = .mk D ∧
      IsPresented D (Sym2.map Sum.inl '' PX ∪ Sym2.map Sum.inr '' PY ∪
          {s(Sum.inl (a (Fin.last n₁)), Sum.inr (b (Fin.last n₂)))})
        fun j => Sum.elim (fun i => Sum.inl (a i.castSucc)) (fun i => Sum.inr (b i.castSucc))
          (finSumFinEquiv.symm (Fin.cast h'.symm j)) := by
  let Cs : ∀ v : Bool, StableNodalCurve (cond v g₂ g₁) (cond v n₂ n₁ + 1) := fun v =>
    Bool.rec (motive := fun v => StableNodalCurve (cond v g₂ g₁) (cond v n₂ n₁ + 1)) A B v
  obtain ⟨D, hD⟩ := exists_isGluing
    (isGluingPattern_sep (fun v => cond v g₂ g₁) (fun v => cond v n₂ n₁) h h') Cs
  refine ⟨D, glueSepMap_eq (gs := fun v => cond v g₂ g₁) (ns := fun v => cond v n₂ n₁) h h' hD, ?_⟩
  obtain ⟨e, he, hme⟩ := IsPresented.glueTwo (Cs := Cs) hA hB hD
  refine ⟨e, he, fun j => (hme j).trans (congrArg e.toEquiv ?_)⟩
  suffices key : ∀ t : Fin n₁ ⊕ Fin n₂, (fun l : Σ v, Fin (cond v n₂ n₁ + 1) => Bool.rec
      (motive := fun v => Fin (cond v n₂ n₁ + 1) → X ⊕ Y) (fun i => Sum.inl (a i))
      (fun i => Sum.inr (b i)) l.1 l.2) (Sum.elim (fun a => ⟨false, a.castSucc⟩)
        (fun b => ⟨true, b.castSucc⟩) t) =
      Sum.elim (fun i => Sum.inl (a i.castSucc)) (fun i => Sum.inr (b i.castSucc)) t from
    key _
  rintro (i | i) <;> rfl

/-- A presentation of a non-separating gluing. -/
theorem exists_presented_glueNonsepMap {C₀ : StableNodalCurve g' (n + 2)} {P : Set (Sym2 X)}
    {m : Fin (n + 2) → X} (hC : IsPresented C₀ P m) (h : g' + 1 = g) :
    ∃ D, glueNonsepMap h (.mk C₀) = .mk D ∧
      IsPresented D (P ∪ {s(m (Fin.last n).castSucc, m (Fin.last (n + 1)))})
        fun j => m j.castSucc.castSucc := by
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => C₀
  refine ⟨D, glueNonsepMap_eq h hD, ?_⟩
  simpa using hC.glueOne hD

end StableMappingClass.Moduli
