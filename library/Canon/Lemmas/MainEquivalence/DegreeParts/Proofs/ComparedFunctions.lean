import Canon.Lemmas.MainEquivalence.DegreeParts.ComparedArrows
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricParts

/-!
# Arrows that compare functions

Let `b` and `c` be sheaves on `R` and `P` with arrows from their inverse images to the functions on
`R'` and `P'`.  For maps from `M` to `R` and `P`, an arrow from the inverse image of `c` to that of
`b` compares them when it keeps the functions on `M'`.  Such arrows are kept by inverse images, and
they are invariant when the functions are.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.bijective_pullFunctions`: base change of the functions.
* `MainEquivalence.map_comp_pullFunctions`: inverse images of arrows that compare functions.
* `MainEquivalence.changePull`: inverse images of arrows between inverse images.
* `MainEquivalence.isInvariant_of_map_comp_pullFunctions`, `MainEquivalence.isInvariant_changePull`:
  invariance.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change of the functions** along a map with perfect fibres. -/
theorem bijective_pullFunctions {Y' Y Y₀' Y₀ : Prestack k} {f : Y' ⟶ Y} (hf : HasPerfectFibres f)
    {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} (ht : SSet.leftFibrations t.hom.left)
    (h : IsPullback f₀.hom.left t'.hom.left t.hom.left f.hom.left) (sq : t' ≫ f = f₀ ≫ t)
    {b : qcohHo.obj (op Y)} {β : (sheafPullback f).obj b ⟶ Tori.unitSheaf Y'}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback f).map x ≫ β)
    (N : qcohHo.obj (op Y₀)) : Function.Bijective fun x : N ⟶ (sheafPullback t).obj b =>
      (sheafPullback f₀).map x ≫ pullFunctions sq β := by
  rw [pullFunctions_eq]
  exact bijective_squareArrow (sheafPullback_unitSheaf t') (couniversal_of_isPullback hf ht h
    sq.symm rfl rfl (sheafPullback_square sq) β hβ) N

variable {R' R M' M P' P D' D : Prestack k} {ρ : R' ⟶ R} {m : M' ⟶ M} {τ' : M' ⟶ R'} {τ : M ⟶ R}
  (sM : τ' ≫ ρ = m ≫ τ) {g : P' ⟶ P} {r' : M' ⟶ P'} {r : M ⟶ P} (sP : r' ≫ g = m ≫ r)
  {h : D' ⟶ D} {d' : D' ⟶ M'} {d : D ⟶ M} (sD : d' ≫ m = h ≫ d) {b : qcohHo.obj (op R)}
  {β : (sheafPullback ρ).obj b ⟶ Tori.unitSheaf R'} {c : qcohHo.obj (op P)}
  {w : (sheafPullback g).obj c ⟶ Tori.unitSheaf P'}
  {ω : (sheafPullback r).obj c ⟶ (sheafPullback τ).obj b}
  (hω : (sheafPullback m).map ω ≫ pullFunctions sM β = pullFunctions sP w)

include hω sD in
/-- **Arrows that compare functions** stay such in squares. -/
theorem map_comp_pullFunctions {δ : D ⟶ R} (hδ : d ≫ τ = δ) {δ' : D' ⟶ R'} (hδ' : d' ≫ τ' = δ')
    (sδ : δ' ≫ ρ = h ≫ δ) {γ : D ⟶ P} (hγ : d ≫ r = γ) {γ' : D' ⟶ P'} (hγ' : d' ≫ r' = γ')
    (sγ : γ' ≫ g = h ≫ γ) :
    (sheafPullback h).map (restrictBetween (sheafPullback d) (sheafPullback_of_comp hγ)
      (sheafPullback_of_comp hδ) ω) ≫ pullFunctions sδ β = pullFunctions sγ w := by
  rw [pullFunctions_eq, pullFunctions_eq] at hω ⊢
  exact map_comp_squareArrow _ _ _ _ hω (sheafPullback_square sD) (sheafPullback_unitSheaf d')
    (sheafPullback_of_comp hγ) (sheafPullback_of_comp hγ') (sheafPullback_of_comp hδ)
    (sheafPullback_of_comp hδ') _ _ _ _

/-- **Arrows that compare functions are invariant** when the functions are. -/
theorem isInvariant_of_map_comp_pullFunctions {L : Type*} [Group L] {α : L → (P ⟶ P)}
    {α' : L → (P' ⟶ P')} (hα : ∀ σ τ, α σ ≫ α τ = α (σ * τ)) {μ : L → (M ⟶ M)} {μ' : L → (M' ⟶ M')}
    (hμ : ∀ σ τ, μ σ ≫ μ τ = μ (σ * τ)) (hr : ∀ σ, μ σ ≫ r = r ≫ α σ)
    (hr' : ∀ σ, μ' σ ≫ r' = r' ≫ α' σ) (sg : ∀ σ, α' σ ≫ g = g ≫ α σ)
    (sm : ∀ σ, μ' σ ≫ m = m ≫ μ σ) (hτ : ∀ σ, μ σ ≫ τ = τ) (hτ' : ∀ σ, μ' σ ≫ τ' = τ')
    (c : ActedObject (fun σ => sheafPullback (α σ)) fun σ τ => sheafPullback_of_comp (hα σ τ))
    {w : (sheafPullback g).obj c.obj ⟶ Tori.unitSheaf P'}
    (hc : ∀ σ, (sheafPullback g).map (c.move σ).hom ≫ pullFunctions (sg σ) w = w)
    {ω : (sheafPullback r).obj c.obj ⟶ (sheafPullback τ).obj b}
    (hω : (sheafPullback m).map ω ≫ pullFunctions sM β = pullFunctions sP w)
    (hβ : Function.Injective fun u : (sheafPullback r).obj c.obj ⟶ (sheafPullback τ).obj b =>
      (sheafPullback m).map u ≫ pullFunctions sM β) :
    ((c.map (sheafPullback r) (hQ := fun σ τ => sheafPullback_of_comp (hμ σ τ)) fun σ =>
      sheafPullback_square (hr σ).symm).onArrows fun σ => sheafPullback_of_comp (hτ σ)).IsInvariant
        ω := by
  simp only [pullFunctions_eq] at hc hω hβ
  exact isInvariant_of_map_comp c _ _ _ _ hω hβ (fun σ => sheafPullback_square (sg σ))
    (fun σ => sheafPullback_unitSheaf (α' σ)) hc (fun σ => sheafPullback_square (sm σ))
    (fun σ => sheafPullback_unitSheaf (μ' σ)) _ (fun σ => sheafPullback_square (hr' σ).symm) _
    fun σ => sheafPullback_of_comp (hτ' σ)

section Change

variable {Z Y U : Prestack k} {e : Z ⟶ M} {q : Z ⟶ Y} {a : Y ⟶ P} (sq : e ≫ r = q ≫ a) {s : Z ⟶ U}
  {v : U ⟶ R} (sq' : e ≫ τ = s ≫ v) (ω : (sheafPullback r).obj c ⟶ (sheafPullback τ).obj b)

/-- The pullback of an arrow between pullbacks, as one between other pullbacks. -/
def changePull : (sheafPullback q).obj ((sheafPullback a).obj c) ⟶
    (sheafPullback s).obj ((sheafPullback v).obj b) :=
  changeArrow (sheafPullback e) (sheafPullback_square sq) (sheafPullback_square sq') ω

/-- **Restrictions of such arrows.** -/
theorem pullArrow_changePull {A D : Prestack k} {d : D ⟶ M} {γ : D ⟶ P} (hγ : d ≫ r = γ) {δ : D ⟶ R}
    (hδ : d ≫ τ = δ) {z : A ⟶ Z} {E : A ⟶ D} (hE : z ≫ e = E ≫ d) {j : A ⟶ U} (hj : z ≫ s = j)
    (hj' : E ≫ δ = j ≫ v) : ∃ (h : _) (h' : _), pullArrow z hj (changePull sq sq' ω) =
      eqToHom h ≫ (sheafPullback E).map (restrictBetween (sheafPullback d)
        (sheafPullback_of_comp hγ) (sheafPullback_of_comp hδ) ω) ≫ eqToHom h' := by
  have w : z ≫ q ≫ a = E ≫ γ := by rw [← sq, ← hγ, ← Category.assoc, hE, Category.assoc]
  have h : sheafPullback a ⋙ sheafPullback q ⋙ sheafPullback z =
      sheafPullback γ ⋙ sheafPullback E := by
    rw [← sheafPullback_comp, ← sheafPullback_comp, ← sheafPullback_comp, Category.assoc, w]
  replace h := Functor.congr_obj h c
  exact ⟨h, _, restrictArrow_changeArrow _ _ _ (sheafPullback_of_comp hδ) (sheafPullback_of_comp hγ)
    (sheafPullback E) (sheafPullback_square hE.symm) (sheafPullback_of_comp hj)
      (sheafPullback_square hj') h ω⟩

/-- **Images of invariant arrows** are invariant. -/
theorem isInvariant_changePull {L : Type*} [Group L] {α : L → (P ⟶ P)}
    {hα : ∀ σ τ, α σ ≫ α τ = α (σ * τ)} {μ : L → (M ⟶ M)} (hμ : ∀ σ τ, μ σ ≫ μ τ = μ (σ * τ))
    (hr : ∀ σ, μ σ ≫ r = r ≫ α σ) (hτ : ∀ σ, μ σ ≫ τ = τ)
    {c : ActedObject (fun σ => sheafPullback (α σ)) fun σ τ => sheafPullback_of_comp (hα σ τ)}
    {ω : (sheafPullback r).obj c.obj ⟶ (sheafPullback τ).obj b}
    (hω : ((c.map (sheafPullback r) (hQ := fun σ τ => sheafPullback_of_comp (hμ σ τ)) fun σ =>
      sheafPullback_square (hr σ).symm).onArrows fun σ =>
        sheafPullback_of_comp (hτ σ)).IsInvariant ω)
    {ν : L → (Y ⟶ Y)} (hν : ∀ σ τ, ν σ ≫ ν τ = ν (σ * τ)) (ha : ∀ σ, ν σ ≫ a = a ≫ α σ)
    {κ : L → (Z ⟶ Z)} (hκ : ∀ σ τ, κ σ ≫ κ τ = κ (σ * τ)) (hq : ∀ σ, κ σ ≫ q = q ≫ ν σ)
    (he : ∀ σ, κ σ ≫ e = e ≫ μ σ) (hs : ∀ σ, κ σ ≫ s = s) :
    (((c.map (sheafPullback a) (hQ := fun σ τ => sheafPullback_of_comp (hν σ τ)) fun σ =>
      sheafPullback_square (ha σ).symm).map (sheafPullback q)
        (hQ := fun σ τ => sheafPullback_of_comp (hκ σ τ)) fun σ =>
          sheafPullback_square (hq σ).symm).onArrows fun σ =>
            sheafPullback_of_comp (hs σ)).IsInvariant (changePull sq sq' ω) :=
  isInvariant_changeArrow _ _ _ c _ _ hω _ _ (fun σ => sheafPullback_square (he σ).symm) _

end Change

end MainEquivalence
