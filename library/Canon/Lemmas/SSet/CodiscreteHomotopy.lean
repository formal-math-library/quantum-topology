import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.Lemmas.SSet.CodiscreteMaps

/-! # Homotopy facts about codiscrete and constant simplicial sets

Maps into the codiscrete simplicial set `SSet.codisc T` are labellings of vertices: they extend
along monomorphisms, so `codisc T` is a Kan complex for `T` nonempty, any two of them are
homotopic, and the loop object of `codisc T` has one simplex in each degree. Maps into a constant
simplicial set do not change along a homotopy. A homotopy equivalence is a weak equivalence in the
Kan-test form `SSet.IsWeakEquivalence`. -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TypeCat Opposite

namespace SSet

namespace codisc

/-- The loop object of `codisc T` at any vertex has at most one simplex in each degree: every
vertex of `Δ[k] ⊗ Δ[1]` lies over `∂Δ[1]`, where a loop is pinned to the basepoint. -/
theorem loopLevel_subsingleton (T : Type u) (t : 𝟙_ SSet.{u} ⟶ codisc T) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((SSet.SymmetricSpectrum.loopLevel (codisc T) t).obj k) := by
  constructor
  rintro ⟨l, hl⟩ ⟨l', hl'⟩
  apply Subtype.ext
  refine hom_ext fun p => ?_
  have hp : p.2 ∈ (∂Δ[1]).obj (op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 1]
    trivial
  have e1 := congrArg (fun F => F.app (op ⦋0⦌) (p.1, ⟨p.2, hp⟩) 0) hl
  have e2 := congrArg (fun F => F.app (op ⦋0⦌) (p.1, ⟨p.2, hp⟩) 0) hl'
  exact e1.trans e2.symm

end codisc

/-- A homotopy equivalence is a weak equivalence (in the Kan-test form). -/
theorem isWeakEquivalence_of_simplicialHomotopyEquiv {X Y : SSet.{u}} (f : X ⟶ Y) (s : Y ⟶ X)
    (H₁ : SSet.Homotopy (f ≫ s) (𝟙 X)) (H₂ : SSet.Homotopy (s ≫ f) (𝟙 Y)) :
    SSet.IsWeakEquivalence f := fun K _ => by
  refine ⟨fun g => ⟨s ≫ g, .rel _ _ ⟨?_⟩⟩, fun h h' e => ?_⟩
  · have H := homotopyComp H₁ g
    rw [Category.assoc, Category.id_comp] at H
    exact H
  have key : ∀ a b : X ⟶ K,
      Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b →
      Relation.EqvGen (fun a b : Y ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (s ≫ a) (s ≫ b) := by
    intro a b hab
    induction hab with
    | rel a b H =>
      exact .rel _ _ ⟨SSet.RelativeMorphism.Homotopy.precomp H.some
        (SSet.RelativeMorphism.botEquiv.symm s) (Subsingleton.elim _ _)⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have back : ∀ k : Y ⟶ K,
      Relation.EqvGen (fun a b : Y ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (s ≫ f ≫ k) k := by
    intro k
    refine .rel _ _ ⟨?_⟩
    have H := homotopyComp H₂ k
    rw [Category.assoc, Category.id_comp] at H
    exact H
  exact .trans _ _ _ (.symm _ _ (back h)) (.trans _ _ _ (key _ _ e) (back h'))

/-- A map from a standard simplex to a constant simplicial set takes one value, so any two maps
into the simplex followed by it agree. -/
theorem comp_eq_comp_of_const {T : Type u} {m : ℕ} {Y : SSet.{u}}
    (G : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) (p q : Y ⟶ Δ[m]) :
    p ≫ G = q ≫ G := by
  rw [← (SSet.yonedaEquiv (n := ⦋m⦌)).symm_apply_apply G]
  rfl

/-- The value of a map from a standard simplex to a constant simplicial set does not change
under precomposition with a map of standard simplices. -/
theorem yonedaEquiv_comp_const {T : Type u} {m m' : ℕ}
    (G : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) (p : Δ[m'] ⟶ Δ[m]) :
    SSet.yonedaEquiv (p ≫ G) = SSet.yonedaEquiv G := by
  rw [← (SSet.yonedaEquiv (n := ⦋m⦌)).symm_apply_apply G]
  rfl

/-- A constant (discrete) simplicial set is a Kan complex: a compatible family of faces takes
one value, and the constant simplex at that value fills the horn. -/
theorem kanComplex_const (T : Type u) :
    KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj T) := by
  rw [KanComplex.iff]
  intro n i f hf
  have hval : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    cases n with
    | zero =>
      intro j k hj hk
      have : j = k := by
        apply Fin.ext
        have := Fin.val_ne_iff.2 hj
        have := Fin.val_ne_iff.2 hk
        omega
      subst this
      rfl
    | succ n =>
      have h' : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
        intro j k hj hk hjk
        have := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
        rwa [yonedaEquiv_comp_const, yonedaEquiv_comp_const] at this
      intro j k hj hk
      rcases lt_trichotomy j k with h | h | h
      · exact h' j k hj hk h
      · subst h; rfl
      · exact (h' k j hk hj h).symm
  refine ⟨(SSet.yonedaEquiv (n := ⦋n + 1⦌)).symm
    (show T from SSet.yonedaEquiv (f (i.succAbove 0) (Fin.succAbove_ne i 0))), fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp_const, Equiv.apply_symm_apply]
  exact hval _ _ _ _

/-- A homotopy between maps into a constant simplicial set does not move any vertex. -/
theorem vertex_comp_eq_of_homotopy_const {X : SSet.{u}} {T : Type u}
    (v : Δ[0] ⟶ X) {a b : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T}
    (H : SSet.Homotopy a b) : v ≫ a = v ≫ b := by
  let s : Δ[1] ⟶ X ⊗ Δ[1] := lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _)
  have hs : ∀ (ι : X ⟶ X ⊗ Δ[1]), ι ≫ fst _ _ = 𝟙 X → v ≫ ι = (v ≫ ι ≫ snd _ _) ≫ s := by
    intro ι hι
    ext1
    · have ht : v ≫ ι ≫ snd X Δ[1] ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      simp only [Category.assoc, s, lift_fst, hι, Category.comp_id]
      rw [reassoc_of% ht]
    · simp [s]
  have h₀ := H.h₀
  have h₁ := H.h₁
  change SSet.ι₀ ≫ H.h = a at h₀
  change SSet.ι₁ ≫ H.h = b at h₁
  rw [show v ≫ a = v ≫ SSet.ι₀ ≫ H.h by rw [h₀], show v ≫ b = v ≫ SSet.ι₁ ≫ H.h by rw [h₁],
    ← Category.assoc, ← Category.assoc, hs _ (SSet.ι₀_fst X),
    hs _ (SSet.ι₁_fst X)]
  simpa only [Category.assoc] using
    comp_eq_comp_of_const (s ≫ H.h) (v ≫ SSet.ι₀ ≫ snd _ _) (v ≫ SSet.ι₁ ≫ snd _ _)

/-- Maps into a constant simplicial set related by the equivalence relation generated by
homotopy agree at every vertex. -/
theorem vertex_comp_eq_of_eqvGen_const {X : SSet.{u}} {T : Type u}
    (v : Δ[0] ⟶ X) {a b : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T}
    (h : Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b) : v ≫ a = v ≫ b := by
  induction h with
  | rel a b H => exact vertex_comp_eq_of_homotopy_const v H.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SSet
