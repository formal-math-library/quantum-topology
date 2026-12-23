/-
The orientations of the determinant line of a bounded operator, and orientations of glued operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoOrientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders
import Canon.MonopoleFloer.Orientation.DeterminantLine

/-!
# Orientations of bounded operators

An operator between Banach spaces which becomes invertible by finitely many further unknowns and
equations gives an orientation of its determinant line.  Signs for a class of operators are
orientations of all of them.  If two operators are glued, then orientations of both give one of the
glued operator.

## Main definitions

* `FurtherProofs.InstantonKnot.BoundedOrientation L`: the orientations of the determinant line of
  the operator `L`.
* `FurtherProofs.InstantonKnot.Joins`: operators which are glued carry one orientation to another.

## Main results

* `Supplements.OperatorOrientation.exists_equiv_units`: an operator has two orientations.
* `FurtherProofs.InstantonKnot.Orients.exists_equiv_units`: signs are orientations.
* `FurtherProofs.InstantonKnot.IsGlueing.joins_iff`: **signs which multiply compare
  orientations**.
-/

open Set Filter Module
open FloerAnalysis.Orientation (Realisation relSign_trans)
open Supplements (OperatorOrientation)
open SingularInstanton (Border relSign relSign_comm relSign_self)

noncomputable section

namespace Supplements.OperatorOrientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- **The two orientations** of an operator are the relative signs to a framing. -/
theorem exists_equiv_units (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (fun _ => 0) ∈ Q0) {f : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) : ∃ e : OperatorOrientation D U0 T0 Q0 ≃ ℤˣ,
      ∀ {g : Border U T} (hg : g.IsFraming D U0 T0 Q0),
        (e (ofFraming hg) : ℤ) = relSign D U0 T0 Q0 f g := by
  have h1 {g : Border U T} (hg : g.IsFraming D U0 T0 Q0) :
      relSign D U0 T0 Q0 f g * relSign D U0 T0 Q0 f g = 1 := by
    nth_rw 1 [relSign_comm hD]
    rw [relSign_trans hD hg hf hg, relSign_self hg U0.zero_mem T0.zero_mem hD.map_zero]
  let φ : OperatorOrientation D U0 T0 Q0 → ℤˣ := Quot.lift
    (fun g => ⟨relSign D U0 T0 Q0 f g.1, relSign D U0 T0 Q0 f g.1, h1 g.2, h1 g.2⟩) fun g k h =>
      Units.ext (by
        change relSign D U0 T0 Q0 f g.1 = relSign D U0 T0 Q0 f k.1
        rw [← relSign_trans hD hf g.2 k.2, h, mul_one])
  have h2 : Function.Injective φ := by
    rintro ⟨g⟩ ⟨k⟩ h
    refine Quot.sound ?_
    have h3 : relSign D U0 T0 Q0 f g.1 = relSign D U0 T0 Q0 f k.1 := congrArg Units.val h
    rw [← relSign_trans hD g.2 hf k.2, relSign_comm hD, h3, h1 k.2]
  exact ⟨.ofBijective φ (h2.bijective_of_nat_card_le (by
    rw [OperatorOrientation, FloerAnalysis.Orientation.natCard_orientations hD hQ h0 hf]
    simp)), fun _ => rfl⟩

end Supplements.OperatorOrientation

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}

variable (E) in
/-- The bounded linear forms. -/
abbrev boundedForms : Set (E → ℝ) := range fun l : E →L[ℝ] ℝ => (l : E → ℝ)

/-- **The orientations of the determinant line** of a bounded operator. -/
abbrev BoundedOrientation (L : E →L[ℝ] F) : Type _ :=
  OperatorOrientation L univ univ (boundedForms E)

/-- The further unknowns and equations of an operator as a border. -/
def border (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : Border E F :=
  ⟨p, q, fun j => (S (0, Pi.single j 1)).1, fun u => (S (u, 0)).2,
    .of fun i j => (S (0, Pi.single j 1)).2 i⟩

/-- Banach spaces as spaces of good sections. -/
private def realisation (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Realisation (⊤ : Submodule ℝ E) (⊤ : Submodule ℝ F)
      (boundedForms E) E F where
  emb := Submodule.subtype _
  tgt := Submodule.subtype _
  emb_injective := Submodule.subtype_injective _
  tgt_injective := Submodule.subtype_injective _
  denseRange_tgt := Function.Surjective.denseRange fun x => ⟨⟨x, trivial⟩, rfl⟩
  exists_form := by
    rintro _ ⟨l, rfl⟩
    exact ⟨l, fun _ => rfl⟩
  forms_separate u h := Subtype.ext (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    fun l => h _ ⟨l, rfl⟩)

private theorem realises (L : E →L[ℝ] F) : (realisation E F).Realises L L where
  isLinearMap := ⟨fun u v => L.map_add u v, fun c u => L.map_smul c u⟩
  mapsTo _ := trivial
  comm _ := rfl
  regular w _ _ := ⟨⟨w, trivial⟩, rfl⟩

/-- A framing and the opposite one are the two orientations of an operator. -/
private theorem exists_equiv_units {L : E →L[ℝ] F} {f : Border E F}
    (hf : f.IsFraming L univ univ (boundedForms E)) : ∃ e : BoundedOrientation L ≃ ℤˣ,
      ∀ {g : Border E F} (hg : g.IsFraming L univ univ (boundedForms E)),
        (e (.ofFraming hg) : ℤ) = relSign L univ univ (boundedForms E) f g :=
  OperatorOrientation.exists_equiv_units (T0 := ⊤) (Q0 := boundedForms E)
    (realises L).isLinearMap (fun _ ⟨l, hl⟩ => ⟨-l, hl ▸ rfl⟩) ⟨0, rfl⟩ hf

private theorem apply_eq_add_sum (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) (x : E)
    (a : Fin p → ℝ) : S (x, a) = S (x, 0) + ∑ j, a j • S (0, Pi.single j 1) := by
  simp_rw [← map_smul]
  rw [← map_sum, ← map_add]
  refine congrArg S (Prod.ext (by simp [Prod.fst_sum]) ?_)
  ext i
  simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- An operator is its corner extended by its border. -/
private theorem isExtension_border (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    (realisation E F).IsExtension (corner S) (border S) S where
  mem _ := trivial
  fst_eq x a := by
    refine (congrArg Prod.fst (apply_eq_add_sum S x a)).trans ?_
    rw [Prod.fst_add, Prod.fst_sum]
    rfl
  snd_eq u a := by
    refine (congrArg Prod.snd (apply_eq_add_sum S u a)).trans ?_
    rw [Prod.snd_add, Prod.snd_sum]
    refine congrArg (fun y : Fin q → ℝ => (S (u, 0)).2 + y) (funext fun i => ?_)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable [CompleteSpace E] [CompleteSpace F] {L : E →L[ℝ] F}
  {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

/-- Invertible operators frame their corner. -/
theorem isFraming_border (hS : S.IsInvertible) (h : corner S = L) :
    (border S).IsFraming L univ univ (boundedForms E) := by
  subst h
  exact (isExtension_border S).isFraming hS (realises _) fun i =>
    ⟨.proj i ∘L .snd ℝ F (Fin q → ℝ) ∘L S ∘L .inl ℝ E _, rfl⟩

/-- The orientation of the operator `L` which is given by an invertible operator that consists of
`L` and of further unknowns and equations. -/
def BoundedOrientation.of (hS : S.IsInvertible) (h : corner S = L) : BoundedOrientation L :=
  .ofFraming (isFraming_border hS h)

/-- **Orientations are given by invertible operators.** -/
theorem BoundedOrientation.exists_of (hL : ContinuousLinearMap.IsFredholm L)
    (o : BoundedOrientation L) : ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ))
      (i : S.IsInvertible) (h : corner S = L), of i h = o := by
  have hf := o.isFraming_framing
  obtain ⟨S, h⟩ := Realisation.exists_isExtension (R := realisation E F) (fun _ => trivial) hf.2.1 L
  have i := h.isInvertible (realises L) hL hf
  refine ⟨_, _, S, i, h.corner_eq, (Quot.sound ?_).trans o.ofFraming_framing⟩
  have h1 := isFraming_border i h.corner_eq
  exact ((h.corner_eq ▸ isExtension_border S).relSign_eq h i i (realises L) h1.2.1 hf.2.1).trans
    (sign_self S)

/-- **A Fredholm operator has two orientations.** -/
theorem BoundedOrientation.nonempty_equiv (hL : ContinuousLinearMap.IsFredholm L) :
    Nonempty (BoundedOrientation L ≃ ℤˣ) :=
  have ⟨_, hf⟩ := (realisation E F).exists_framing (realises L) hL
  ⟨(exists_equiv_units hf).choose⟩

variable {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}

/-- **Signs of a class** are the two orientations of each of its operators. -/
theorem Orients.exists_equiv_units (h : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) :
    ∃ e : BoundedOrientation L ≃ ℤˣ, ∀ {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
      (hS : S.IsInvertible) (hc : corner S = L), (e (BoundedOrientation.of hS hc) : ℤ) = σ S := by
  have hr := realises L
  have hF := h.isFredholm hL
  obtain ⟨f, hf⟩ := (realisation E F).exists_framing hr hF
  obtain ⟨S₀, h₀⟩ := Realisation.exists_isExtension (R := realisation E F) (fun _ => trivial)
    hf.2.1 L
  have i₀ := h₀.isInvertible hr hF hf
  have e₀ := hσ.mul_self (h₀.corner_eq ▸ hL) i₀
  obtain ⟨e, he⟩ := InstantonKnot.exists_equiv_units hf
  refine ⟨e.trans (.mulLeft ⟨σ S₀, σ S₀, e₀, e₀⟩), fun {p q S} hS hc => ?_⟩
  have h1 := Realisation.HasSign.relSign_eq (R := realisation E F) ⟨S₀, h₀, i₀, rfl⟩
    ⟨S, hc ▸ isExtension_border S, hS, rfl⟩ hr hσ hL hf.2.1 (isFraming_border hS hc).2.1
  have h2 : (e (BoundedOrientation.of hS hc) : ℤ) = σ S₀ * σ S :=
    (he (isFraming_border hS hc)).trans h1
  change σ S₀ * (e (BoundedOrientation.of hS hc) : ℤ) = σ S
  rw [h2, ← mul_assoc, e₀, one_mul]

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [CompleteSpace E₂] [CompleteSpace F₂] {ι : Type*}

/-- The operator `R`, glued to operators that give the orientation `o₂`, in the end gives the
orientation `o` times `s`. -/
def Joins (l : Filter ι) (P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂))
    (R : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)) {L₂ : E₂ →L[ℝ] F₂} {L : E →L[ℝ] F}
    (o₂ : BoundedOrientation L₂) (o : BoundedOrientation L) (s : ℤ) : Prop :=
  ∀ ⦃p₂ q₂ p' q' : ℕ⦄ ⦃S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)⦄
    ⦃S : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)⦄ (i₂ : S₂.IsInvertible) (h₂ : corner S₂ = L₂)
    (i : S.IsInvertible) (h : corner S = L), BoundedOrientation.of i₂ h₂ = o₂ →
      BoundedOrientation.of i h = o → HasGluedSign l P (comparable L) ⟨fun K => sign S K⟩ R S₂ s

variable {l : Filter ι} [l.NeBot]
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂} {L₂ : E₂ →L[ℝ] F₂}
  {R : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}

/-- **Signs which multiply** compare orientations. -/
theorem IsGlueing.joins_iff (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hm : Multiplies l P 1 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hσ : Orients 𝒟 σ) (h𝒟 : hull 𝒟 = 𝒟) (hR : corner R ∈ 𝒟₁) (i : R.IsInvertible) (hL₂ : L₂ ∈ 𝒟₂)
    (hL : L ∈ 𝒟) {e₂ : BoundedOrientation L₂ ≃ ℤˣ} {e : BoundedOrientation L ≃ ℤˣ}
    (he₂ : ∀ {p q : ℕ} {S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)} (hS : S.IsInvertible)
      (hc : corner S = L₂), (e₂ (BoundedOrientation.of hS hc) : ℤ) = σ₂ S)
    (he : ∀ {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : S.IsInvertible)
      (hc : corner S = L), (e (BoundedOrientation.of hS hc) : ℤ) = σ S)
    (o₂ : BoundedOrientation L₂) (o : BoundedOrientation L) (s : ℤ) :
    Joins l P R o₂ o s ↔ s = σ₁ R * (e₂ o₂ * e o) := by
  have h1 : comparable L = 𝒟 := Subset.antisymm (fun T hT => h𝒟 ▸ ⟨L, hL, hT⟩) fun T hT =>
    h.whole.sub_mem hL hT
  have key {p₂ q₂ p' q' : ℕ} {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
      {S : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} (i₂ : S₂.IsInvertible) (h₂ : corner S₂ = L₂)
      (i' : S.IsInvertible) (h' : corner S = L) : ∃ ε > 0, ∀ᶠ j in l, ∀ T ∈ 𝒟,
        (P j).IsSplit T ((corner R).prodMap (corner S₂)) ε →
          sign S ((P j).glued T (together R S₂)) = σ₁ R * (σ₂ S₂ * σ S) := by
    obtain ⟨ε, hε, e⟩ := hm R S₂ hR (h₂ ▸ hL₂) i i₂
    obtain ⟨ε', hε', e'⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i i₂)
    rw [corner_together] at e'
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    filter_upwards [e, e'] with j f f' T hT k
    rw [← hσ.mul_eq_sign (h' ▸ hL) (by rwa [Pieces.corner_glued]) i'
      (f' T (k.mono (min_le_right _ _))), f T hT (k.mono (min_le_left _ _)), zero_mul, pow_zero]
    ring
  constructor
  · intro hs
    obtain ⟨p₂, q₂, S₂, i₂, h₂, rfl⟩ := o₂.exists_of (h.second.isFredholm hL₂)
    obtain ⟨p', q', S, i', h', rfl⟩ := o.exists_of (h.whole.isFredholm hL)
    obtain ⟨ε, hε, f⟩ := hs i₂ h₂ i' h' rfl rfl
    obtain ⟨ε', hε', f'⟩ := key i₂ h₂ i' h'
    obtain ⟨j, f, f', T, hT, k⟩ := (f.and (f'.and (h.exists_isSplit hR (h₂ ▸ hL₂)
      (lt_min hε hε')))).exists
    rw [he₂, he, ← f T (h1 ▸ hT) (k.mono (min_le_left _ _))]
    exact f' T hT (k.mono (min_le_right _ _))
  · rintro rfl _ _ _ _ S₂ S i₂ h₂ i' h' rfl rfl
    rw [he₂, he, h1]
    exact key i₂ h₂ i' h'

end FurtherProofs.InstantonKnot
