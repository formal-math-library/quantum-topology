import Canon.Lemmas.MainEquivalence.DegreeParts.StrataEquivalence

/-!
# Invariant arrows between objects that a group fixes

Let a functor `R` be fixed by functors that a finite group indexes.  An arrow `R M ⟶ R N` that the
group fixes comes from exactly one arrow `M ⟶ N`, when `R` has universal arrows that on strata are
sums over one orbit of the group: for example for inverse images along a quotient by the group.

See more: Grothendieck, *Sur quelques points d'algèbre homologique*, Chapter 5.

## Main definitions

* `ActedObject.ofFixed`: the value of a fixed functor, with the trivial action.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_map_of_strata`: descent of invariant arrows.
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

/-- The value of a functor that the group fixes, with the trivial action. -/
def ActedObject.ofFixed {A C H : Type*} [Category* A] [Category* C] [Group H] {P : H → C ⥤ C}
    {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) (M : A) :
    ActedObject P hP where
  obj := s.obj M
  move σ := eqToIso (Functor.congr_obj (hs σ) M).symm
  move_mul σ τ := by simp [restrictArrow, eqToHom_map]

variable {A B H : Type*} [Category* A] [Category* B] [Group H] [Finite H] {P : H → B ⥤ B}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {R : A ⥤ B} (hR : ∀ σ, R ⋙ P σ = R) {M N : A}

/-- **Invariant arrows between objects that a group fixes** come from the base. -/
theorem existsUnique_map_of_strata [Preadditive A] [IsIdempotentComplete A]
    [HasColimitsOfShape (Discrete Unit) A]
    (hu : ∃ (G : A) (u : R.obj M ⟶ R.obj G), R.IsUniversalArrowTo u)
    (hG : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X)) {κ : Type*} {U : κ → Type*}
    [∀ s, Category* (U s)] (J : ∀ s, A ⥤ U s) [∀ s, PreservesColimitsOfShape (Discrete Unit) (J s)]
    (hJ : ∀ {X Y : A} (f : X ⟶ Y), (∀ s, IsIso ((J s).map f)) → IsIso f)
    (hE : ∀ s, ∃ (E : Type) (S : E → (B ⥤ U s)) (hS : ∀ f, R ⋙ S f = J s),
      (∀ {G : A} {u : R.obj M ⟶ R.obj G}, R.IsUniversalArrowTo u → ∀ Z, Function.Bijective
        fun (φ : (J s).obj G ⟶ Z) f => restrictArrow (S f) (hS f) u ≫ φ) ∧
      ∃ e₀ : E, ∀ e, ∃ σ, P σ ⋙ S e₀ = S e) {φ : R.obj M ⟶ R.obj N}
    (hφ : ((ActedObject.ofFixed (hP := hP) hR M).onArrows hR).IsInvariant φ) :
    ∃! ψ : M ⟶ N, R.map ψ = φ := by
  have := Fintype.ofFinite H
  obtain ⟨G, u, hu⟩ := hu
  have h₁ : ((ActedObject.ofFixed (hP := hP) hR M).onArrows hR).IsInvariant (𝟙 (R.obj M)) :=
    fun σ => by simp [ActedObject.onArrows, ActedObject.ofFixed, restrictArrow]
  suffices h : ∃! ψ : M ⟶ N, ∀ _ : Unit, 𝟙 (R.obj M) ≫ R.map ψ = φ by
    simpa only [Category.id_comp, forall_const] using h
  refine existsUnique_of_strata (fun _ => (ActedObject.ofFixed (hP := hP) hR M).onArrows hR)
    (fun _ => hu) (fun _ => hG _ Fintype.card_ne_zero _) (fun _ => h₁) J hJ (fun s Z ψ hψ => ?_)
    (fun _ => φ) fun _ => hφ
  obtain ⟨E, S, hS, hE, e₀, he⟩ := hE s
  refine existsUnique_on_stratum (I := Unit) _ (fun _ => hu) (fun _ => h₁) (fun _ => hS)
    (fun _ => hE hu) (L := fun _ => Unit) (fun _ _ => e₀) (fun _ f => ?_) (fun Z => ?_) Z ψ hψ
  · obtain ⟨σ, h⟩ := he f
    obtain ⟨τ, hτ, h'⟩ := (ActedObject.ofFixed (hP := hP) hR M).exists_restrictArrow_act hR σ h
      (hS e₀) (hS f)
    exact ⟨⟨⟩, σ, τ, hτ, h'⟩
  · have h₂ : restrictArrow (S e₀) (hS e₀) (𝟙 (R.obj M)) =
        eqToHom (Functor.congr_obj (hS e₀) M) := by simp [restrictArrow]
    refine ⟨fun φ ψ h => ?_, fun y =>
      ⟨eqToHom (Functor.congr_obj (hS e₀) M).symm ≫ y ⟨⟨⟩, ⟨⟩⟩, funext fun l => ?_⟩⟩
    · have h' := congrFun h ⟨⟨⟩, ⟨⟩⟩
      simp only [h₂] at h'
      exact (cancel_epi _).1 h'
    · simp only [h₂]
      simp

end SatakeTheory.MainEquivalence
