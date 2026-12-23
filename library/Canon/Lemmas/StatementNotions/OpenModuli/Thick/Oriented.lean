/-
Orientations of families of complex structures on one surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Member
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Types

/-!
# Oriented families of complex structures

An orientation of a surface gives one of every family of complex structures on the surface. Smooth
isomorphisms carry these orientations to each other up to the signs of mapping classes.

## Main definitions

* `StatementNotions.OpenModuli.OrientationTheory.IsSmooth.orient`: the orientation of a family.

## Main results

* `StatementNotions.OpenModuli.OrientationTheory.IsSmooth.carries_orient`
* `StatementNotions.OpenModuli.OrientationTheory.IsSmooth.exists_isIso`
-/

open ChainFactorization Function
open scoped Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ} {Y : SurfaceFamily α β 0}

theorem SurfaceFamily.isSmoothIso_comap (J : Y.Structures n) :
    IsSmoothIso (Y.comap fun _ => 0) (family J) fun _ x => x := by
  have h : IsSmoothIso (Y.comap fun _ => 0)
      (family (Structures.comap (fun _ : Fin (n + 1) => 0) default)) fun _ x => x :=
    ((isSmoothIso_family_default Y).symm (ψ := fun _ x => x) fun _ _ => rfl).comap _
  exact h.trans (isSmoothIso_family _ J)

/-- An isomorphism of families of complex structures on one surface is a mapping class, followed by
isotopies. -/
theorem SurfaceFamily.IsIso.exists_map {J J' : Y.Structures n}
    {φ : ExtendedSimplex n → Y.carrier → Y.carrier} (h : IsIso (family J) (family J') φ) :
    ∃ (γ : Y.diffeomorphisms) (ψ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars),
      (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex ψ ∧ (∀ b x, φ b x = (ψ b).1 (γ.1 x)) ∧
        Y.teichmullerSetoid n (J.map γ) J' := by
  obtain ⟨γ, ψ, hψ, hφ⟩ := h.isSmoothIso.exists_isSimplex
  refine ⟨γ, ψ, hψ, hφ, ψ, hψ, ?_⟩
  have e : (fun b => φ b ∘ γ.1.symm) = fun b x => (ψ b).1 x := funext₂ fun b x => by
    rw [comp_apply, hφ, γ.1.apply_symm_apply]
  exact e ▸ ((isIso_map γ J).symm fun _ => γ.1.symm_apply_apply).trans h

namespace OrientationTheory.IsSmooth

variable {T : OrientationTheory L} (hT : T.IsSmooth) (o : T.Or Y)

/-- The orientation of a family of complex structures on an oriented surface. -/
def orient (J : Y.Structures n) : T.Or (family J) :=
  (hT.exists_carries (isSmoothIso_comap J) (T.comap (fun _ => 0) o)).choose

theorem carries_comap_orient (J : Y.Structures n) :
    T.Carries (X := Y.comap fun _ => 0) (Y := family J) (fun _ x => x) (T.comap (fun _ => 0) o)
      (hT.orient o J) :=
  (hT.exists_carries (isSmoothIso_comap J) (T.comap (fun _ => 0) o)).choose_spec

theorem comap_orient (θ : Fin (m + 1) → Fin (n + 1)) (J : Y.Structures n) :
    T.comap θ (hT.orient o J) = hT.orient o (J.comap θ) := by
  refine hT.eq_of_carries (isSmoothIso_comap (J.comap θ)) ?_ (hT.carries_comap_orient o _)
  exact hT.carries_trans (isIso_comap_comp (fun _ => 0) θ Y).isSmoothIso
    ((isSmoothIso_comap J).comap θ) (T.comap_comp (fun _ => 0) θ o)
    (hT.carries_comap θ (isSmoothIso_comap J) (hT.carries_comap_orient o J))

/-- Constant families of diffeomorphisms carry the orientations to each other up to the signs of
mapping classes. -/
theorem carries_orient_const (γ : Y.diffeomorphisms) (J J' : Y.Structures n) :
    T.Carries (X := family J) (Y := family J') (fun _ => γ.1) (hT.orient o J)
      (if Even (T.parity (γ : Y.MappingClassGroup)) then hT.orient o J'
        else T.neg (hT.orient o J')) := by
  have h := (isSmoothIso_comap J).symm (ψ := fun _ x => x) fun _ _ => rfl
  have h' := IsSmoothIso.comap (m := n) γ.2 fun _ => 0
  have h1 := hT.carries_symm (isSmoothIso_comap J) h (fun _ _ => rfl) (hT.carries_comap_orient o J)
  have h2 := hT.carries_trans h h' h1 (hT.carries_comap (fun _ => 0) γ.2 (hT.carries_parity γ o))
  have h3 : T.Carries (X := Y.comap fun _ => 0) (Y := family J') (fun _ x => x)
      (T.comap (fun _ => 0) (if Even (T.parity (γ : Y.MappingClassGroup)) then o else T.neg o))
      (if Even (T.parity (γ : Y.MappingClassGroup)) then hT.orient o J'
        else T.neg (hT.orient o J')) := by
    split_ifs
    · exact hT.carries_comap_orient o J'
    · rw [T.comap_neg]
      exact T.carries_neg (hT.carries_comap_orient o J')
  have h4 := hT.carries_trans (h.trans h') (isSmoothIso_comap J') h2 h3
  exact h4

/-- Smooth isomorphisms carry the orientations to each other up to the signs of mapping classes. -/
theorem carries_orient {J J' : Y.Structures n} {φ : ExtendedSimplex n → Y.carrier → Y.carrier}
    (γ : Y.diffeomorphisms) {ψ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars}
    (hψ : (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex ψ)
    (hφ : ∀ b x, φ b x = (ψ b).1 (γ.1 x)) :
    T.Carries (X := family J) (Y := family J') φ (hT.orient o J)
      (if Even (T.parity (γ : Y.MappingClassGroup)) then hT.orient o J'
        else T.neg (hT.orient o J')) := by
  have h := hT.carries_trans (isSmoothIso_of_mem γ.2 J J') (isSmoothIso_of_isSimplex hψ J' J')
    (hT.carries_orient_const o γ J J') (hT.carries_isotopy J' hψ _)
  exact (funext₂ hφ : φ = fun b => (fun x => (ψ b).1 x) ∘ γ.1) ▸ h

/-- The equivalent families of the Teichmüller space are isomorphic as oriented families. -/
theorem exists_isIso_of_teichmuller {J J' : Y.Structures n} (h : Y.teichmullerSetoid n J J') :
    ∃ ψ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars,
      IsIso (family J) (family J') (fun b x => (ψ b).1 x) ∧
        T.Carries (X := family J) (Y := family J') (fun b x => (ψ b).1 x) (hT.orient o J)
          (hT.orient o J') := by
  obtain ⟨ψ, hψ, h⟩ := h
  have h1 := hT.carries_orient o (J := J) (J' := J') 1 hψ fun _ _ => rfl
  rw [if_pos ((hT.even_parity_iff 1 o).2 (T.carries_refl o))] at h1
  exact ⟨ψ, h, h1⟩

/-- **An isomorphism** of families of complex structures on one surface comes from a mapping
class. -/
theorem exists_map {J J' : Y.Structures n} {φ : ExtendedSimplex n → Y.carrier → Y.carrier}
    (h : IsIso (family J) (family J') φ) {k : ℤ} (ho : T.Carries (X := family J) (Y := family J') φ
      (if Even k then hT.orient o J else T.neg (hT.orient o J)) (hT.orient o J')) :
    ∃ γ : Y.diffeomorphisms, Y.teichmullerSetoid n (J.map γ) J' ∧
      Even (T.parity (γ : Y.MappingClassGroup) + k) ∧
        ∀ A, h.isEmbeddingFamily.arcs A = (IsSmoothIso.isEmbeddingFamily γ.2).arcs A := by
  obtain ⟨γ, ψ, hψ, hφ, hγ⟩ := h.exists_map
  refine ⟨γ, hγ, ?_, fun A => ?_⟩
  · have h1 := hT.carries_orient o (J := J) (J' := J') γ hψ hφ
    rw [Int.even_add]
    by_cases hk : Even k
    · rw [if_pos hk] at ho
      refine ⟨fun _ => hk, fun _ => by_contra fun hγ => ?_⟩
      rw [if_neg hγ] at h1
      exact hT.neg_ne _ (hT.eq_of_carries h.isSmoothIso h1 ho)
    · rw [if_neg hk] at ho
      refine ⟨fun hγ => ?_, fun h => (hk h).elim⟩
      rw [if_pos hγ] at h1
      exact (hT.neg_ne _ (hT.eq_of_carries h.isSmoothIso (T.carries_neg h1) ho)).elim
  · have h1 := (isSmoothIso_of_isSimplex hψ J J').isEmbeddingFamily
    exact ((isSmoothIso_of_mem γ.2 J J').isEmbeddingFamily.arcs_comp h1 h.isEmbeddingFamily hφ
      A).trans (mapArcs_eq_self (ψ _).2 (h1.isLocalDiffeomorph_apply _) _)

/-- **Oriented families with constant collars** are families of complex structures on the surface of
a type. -/
theorem exists_isIso (o : ∀ i : ThickType α β, T.Or i.surface) {X : SurfaceFamily α β n}
    (hX : X.IsThick) (a : T.Or X) : ∃ (i : ThickType α β) (J : i.surface.Structures n) (k : ℤ)
      (φ : ExtendedSimplex n → i.surface.carrier → X.carrier), IsIso (family J) X φ ∧
        T.Carries (X := family J) φ
          (if Even k then hT.orient (o i) J else T.neg (hT.orient (o i) J)) a := by
  obtain ⟨φ, hφ⟩ := ThickType.exists_isSmoothIso (hX.comap fun _ : Fin 1 => 0)
  obtain ⟨J, hJ⟩ := hX.exists_isIso hφ
  obtain ⟨b, hb⟩ := T.exists_carries hJ (hT.orient (o _) J)
  rcases hT.eq_or_eq_neg a b with rfl | rfl
  · exact ⟨_, J, 0, _, hJ, by simpa using hb⟩
  · exact ⟨_, J, 1, _, hJ, by simpa using T.carries_neg hb⟩

end OrientationTheory.IsSmooth

end StatementNotions.OpenModuli

end
