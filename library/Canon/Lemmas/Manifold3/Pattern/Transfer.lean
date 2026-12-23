/-
Realisations along isomorphisms of patterned pieces.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Group
import Canon.Lemmas.Manifold3.Pattern.Decomposition

/-!
# Transfer of realisations

The pieces of a hierarchy are known up to isomorphism: the child of a cut is a stabiliser in the
parent group with its halves of faces, the piece below it is the group of a component with its
lifted faces.  A realisation passes along such an isomorphism, and so the induction over the
hierarchy may use realisations of pieces isomorphic to the children.

## Main results

* `Manifold3.Pattern.Realisation.congr`: the transfer.
* `Manifold3.Pattern.Realisation.ofWalls`: the base of the induction, a finite right-angled
  family of planes as a realisation of a piece with trivial group.
* `Manifold3.Pattern.GluingStep.nonempty_realisation`: the step of the induction up to
  isomorphism of the children.
-/

open Hyperbolic

noncomputable section

namespace Manifold3.Pattern

variable {G G' : Type} [Group G] [Group G'] {F F' : Type} [MulAction G F] [MulAction G' F']
  {D : SimpleGraph F} {D' : SimpleGraph F'} {σ : F → F → F → SignType}
  {σ' : F' → F' → F' → SignType}

/-- A realisation of a piece gives one of an isomorphic piece. -/
def Realisation.congr (R : Realisation G D σ) (e : G ≃* G') (f : F ≃ F')
    (hf : ∀ (g : G) x, f (g • x) = e g • f x) (hD : ∀ x y, D.Adj x y ↔ D'.Adj (f x) (f y))
    (hσ : ∀ x y z, D.Adj x y → D.Adj y z → D.Adj z x → σ x y z = σ' (f x) (f y) (f z)) :
    Realisation G' D' σ' where
  φ := R.φ.comp e.symm.toMonoidHom
  wall := R.wall ∘ f.symm
  injective := R.injective.comp e.symm.injective
  orientation := by
    rintro _ ⟨g, rfl⟩
    exact R.orientation ⟨e.symm g, rfl⟩
  value_smul g x p := by
    have h := R.value_smul (e.symm g) (f.symm x) p
    rw [show e.symm g • f.symm x = f.symm (g • x) from
      f.injective (by simp [hf])] at h
    exact h
  inner_eq_zero x y h := R.inner_eq_zero _ _ ((hD _ _).2 (by simpa using h))
  inner_le x y hne h := R.inner_le _ _ (f.symm.injective.ne hne)
    fun h' => h (by simpa using (hD _ _).1 h')
  base := R.base
  value_base_pos x := R.value_base_pos _
  finite_near p r := (R.finite_near p r).preimage f.symm.injective.injOn
  finite_dist p r := (R.finite_dist p r).preimage e.symm.injective.injOn
  tripleSign_eq x y z hxy hyz hzx := by
    have h₁ := (hD (f.symm x) (f.symm y)).2 (by simpa using hxy)
    have h₂ := (hD (f.symm y) (f.symm z)).2 (by simpa using hyz)
    have h₃ := (hD (f.symm z) (f.symm x)).2 (by simpa using hzx)
    have := (R.tripleSign_eq _ _ _ h₁ h₂ h₃).trans (hσ _ _ _ h₁ h₂ h₃)
    simpa using this
  conical_or_cusp := by
    have h1 : (R.φ.comp e.symm.toMonoidHom).range = R.φ.range := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.symm.surjective,
        ← MonoidHom.range_eq_map]
    have h2 : (Set.range fun x => ((R.wall ∘ f.symm) x).refl) =
        Set.range fun x => (R.wall x).refl :=
      f.symm.surjective.range_comp fun x => (R.wall x).refl
    unfold matrixGroup
    rw [h1, h2]
    exact R.conical_or_cusp

/-- **The base of the induction.**  A finite right-angled family of planes realises the piece
with trivial group whose adjacent faces have orthogonal planes and show their signs, if every
point at infinity is radial or a cusp of full rank for its reflection group. -/
def Realisation.ofWalls [Subsingleton G] [Finite F] (P : RightAngledWalls F)
    (hadj : ∀ x y, x ≠ y → (D.Adj x y ↔ (P.wall x).inner (P.wall y) = 0))
    (hσ : ∀ x y z, D.Adj x y → D.Adj y z → D.Adj z x →
      tripleSign (P.wall x) (P.wall y) (P.wall z) = σ x y z)
    (hcusp : ∀ z : OnePoint ℂ,
      Kleinian.IsRadialPoint (matrixGroup (1 : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) P.wall) z ∨
        Kleinian.IsBoundedParabolicPoint
          (matrixGroup (1 : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) P.wall) Set.univ z) :
    Realisation G D σ where
  φ := 1
  wall := P.wall
  injective := fun _ _ _ => Subsingleton.elim _ _
  orientation := by
    rintro _ ⟨g, rfl⟩
    exact one_mem _
  value_smul g x p := by
    rw [Subsingleton.elim g 1, one_smul]
    rfl
  inner_eq_zero x y h := (hadj x y h.ne).1 h
  inner_le x y hne h := ((P.inner_eq_zero_or_le x y hne).resolve_left
    fun h0 => h ((hadj x y hne).2 h0))
  base := P.base
  value_base_pos := P.value_base_pos
  finite_near _ _ := Set.toFinite _
  finite_dist _ _ := Set.toFinite _
  tripleSign_eq := hσ
  conical_or_cusp := hcusp

/-- **The step of the induction.**  Given the gluing step, an atoroidal cut whose children are
isomorphic to realised pieces is realised. -/
theorem GluingStep.nonempty_realisation (hstep : GluingStep)
    (hD : CoxeterExtension.IsInvariant G D) {V K N : Type} [MulAction G V] [MulAction G K]
    [MulAction G N] (𝒯 : TreeOfPieces G D σ V K N) (h𝒯 : 𝒯.IsAtoroidal hD)
    (h : ∀ x, ∃ (H : Type) (_ : Group H) (E : Type) (_ : MulAction H E) (DE : SimpleGraph E)
      (σE : E → E → E → SignType) (e : H ≃* MulAction.stabilizer G x) (f : E ≃ 𝒯.Child x),
      (∀ (g : H) a, f (g • a) = e g • f a) ∧
      (∀ a b, DE.Adj a b ↔ (𝒯.childGraph x).Adj (f a) (f b)) ∧
      (∀ a b c, σE a b c = 𝒯.childSign x (f a) (f b) (f c)) ∧
      Nonempty (Realisation H DE σE)) :
    Nonempty (Realisation G D σ) := by
  refine hstep _ _ _ _ hD _ _ _ 𝒯 h𝒯 fun x => ?_
  obtain ⟨H, _, E, _, DE, σE, e, f, hf, hadj, hsign, ⟨R⟩⟩ := h x
  exact ⟨R.congr e f hf hadj fun a b c _ _ _ => hsign a b c⟩

end Manifold3.Pattern

end
