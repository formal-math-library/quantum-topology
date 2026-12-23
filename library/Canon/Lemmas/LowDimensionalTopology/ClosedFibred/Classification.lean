/-
Closed Seifert groups are isomorphic only as their invariants are equal, mirrored, or the flat
pair.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.FlatGroups
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Canon.Lemmas.NormalSurfaces.SeifertClass.TorusBase

/-!
# Isomorphisms of closed Seifert groups

Two groups with normalised pairs over bases that are not spherical are isomorphic exactly when
their invariants agree up to the mirror and the order of the pairs, or they are the flat groups
over the Klein bottle and the pillow.

## Main definitions

* `LowDimensionalTopology.ClosedFibred.Invariants`: the invariants `ε`, `g`, pairs, `b`.
* `LowDimensionalTopology.ClosedFibred.Invariants.Related`: the relation.

## Main results

* `LowDimensionalTopology.ClosedFibred.Invariants.nonempty_mulEquiv_iff`: the classification.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.ClosedFibred

/-- The invariants of a closed Seifert space, the pairs in some order. -/
structure Invariants where
  /-- Whether the base is orientable. -/
  orientable : Bool
  /-- The genus of the base. -/
  genus : ℕ
  /-- The number of exceptional fibres. -/
  card : ℕ
  /-- The multiplicities. -/
  mult : Fin card → ℕ
  /-- The twisting numbers. -/
  twist : Fin card → ℤ
  /-- The obstruction number. -/
  obstruction : ℤ

namespace Invariants

variable (I J : Invariants)

/-- The group of the invariants. -/
abbrev group : Type :=
  SeifertGroup I.orientable I.genus I.mult I.twist I.obstruction

/-- The invariants are normalised, over a base that is not spherical. -/
def IsNormal : Prop :=
  IsAdmissible I.orientable I.genus I.mult I.twist

/-- Equal invariants up to the mirror and the order of the pairs. -/
def SameUpToMirror : Prop :=
  I.orientable = J.orientable ∧ I.genus = J.genus ∧
    ∃ σ : Fin I.card ≃ Fin J.card, (∀ i, J.mult (σ i) = I.mult i) ∧
      ((∀ i, J.twist (σ i) = I.twist i) ∧ J.obstruction = I.obstruction ∨
        (∀ i, J.twist (σ i) = I.mult i - I.twist i) ∧ J.obstruction = -I.obstruction - I.card)

/-- The flat group over the Klein bottle. -/
def IsFlatKlein : Prop :=
  I.orientable = false ∧ I.genus = 2 ∧ I.card = 0 ∧ I.obstruction = 0

/-- The flat group over the pillow. -/
def IsFlatPillow : Prop :=
  I.orientable = true ∧ I.genus = 0 ∧ I.card = 4 ∧ I.obstruction = -2 ∧
    ∀ i, I.mult i = 2 ∧ I.twist i = 1

/-- Invariants of isomorphic groups. -/
def Related : Prop :=
  I.SameUpToMirror J ∨ I.IsFlatKlein ∧ J.IsFlatPillow ∨ I.IsFlatPillow ∧ J.IsFlatKlein

variable {I J}

/-- The mirror is over the identity of the base. -/
theorem toOrbifold_mirror {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β γ : Fin r → ℤ} {b c : ℤ}
    {M : SeifertGroup ε g α β b ≃* SeifertGroup ε g α γ c}
    (hM : ∀ a, M (PresentedGroup.of a) = mirrorGen ε g α γ c a) (x : SeifertGroup ε g α β b) :
    toOrbifold ε g α γ c (M x) = toOrbifold ε g α β b x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (toOrbifold ε g α γ c).comp M.toMonoidHom)
    (ψ := toOrbifold ε g α β b) fun a => ?_) x
  have hnone : ∀ β b, toOrbifold ε g α β b (PresentedGroup.of none) = 1 := fun _ _ =>
    PresentedGroup.toGroup.of _
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hM]
  rcases a with _ | (i | p) <;> simp [mirrorGen, hnone, toOrbifold_of]

/-- **An isomorphism that keeps the fibre.** -/
theorem sameUpToMirror_of_descent (hI : I.IsNormal) (hJ : J.IsNormal) (φ : I.group ≃* J.group)
    {eQ : OrbifoldGroup I.orientable I.genus I.mult ≃* OrbifoldGroup J.orientable J.genus J.mult}
    {s : ℤˣ} (heQ : ∀ x, eQ (toOrbifold _ _ _ _ _ x) = toOrbifold _ _ _ _ _ (φ x))
    (hs : φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ)) :
    I.SameUpToMirror J := by
  obtain ⟨ε, g, r, α, β, b⟩ := I
  obtain ⟨ε', g', r', α', β', b'⟩ := J
  dsimp only [IsNormal, group] at *
  have := hI.infinite
  have := hJ.infinite
  have hg : ε = false → 0 < g := fun e => Nat.pos_of_ne_zero (hI.crosscap e)
  have hg' : ε' = false → 0 < g' := fun e => Nat.pos_of_ne_zero (hJ.crosscap e)
  obtain ⟨d, hd, hε, hgg, hrest⟩ := exists_degree_invariants hI.isConeTorsion hJ.isConeTorsion
    hJ.not_isOfFinOrder hg hg' hI.range hJ.range heQ hs
  subst hε hgg
  refine ⟨rfl, rfl, ?_⟩
  by_cases hsd : s * d = 1
  · obtain ⟨hb, -, σ, hσ⟩ := hrest hsd
    exact ⟨σ, fun i => (hσ i).1, Or.inl ⟨fun i => (hσ i).2.1, hb.symm⟩⟩
  -- the mirror of the target
  let γ : Fin r' → ℤ := fun i => α' i - β' i
  obtain ⟨M, hM⟩ := exists_mirrorEquiv (ε := ε) (g := g) (β := β') (b := b') (γ := γ)
    (c := -b' - r') (fun _ => rfl) rfl
  have hγ : ∀ i, 0 < γ i ∧ γ i < α' i := fun i => by
    have := hJ.range i
    simp only [γ]
    omega
  have hJ' : IsAdmissible ε g α' γ := ⟨hγ, hJ.crosscap, hJ.char_le⟩
  have hs' : (φ.trans M) (PresentedGroup.of none) = PresentedGroup.of none ^ ((-s : ℤˣ) : ℤ) := by
    rw [MulEquiv.trans_apply, hs, map_zpow, hM]
    simp [mirrorGen, zpow_neg]
  obtain ⟨d', hd', -, -, hrest'⟩ := exists_degree_invariants (φ := φ.trans M) (eQ := eQ)
    hI.isConeTorsion hJ.isConeTorsion hJ'.not_isOfFinOrder hg hg' hI.range hγ
    (fun x => by rw [MulEquiv.trans_apply, toOrbifold_mirror hM]; exact heQ x) hs'
  -- the degree is that of the base map
  obtain ⟨χ, hχ, he⟩ := exists_isEquivariant_orbifold (ε := ε) (g := g)
    (fun i => by have := hJ.two_le i; omega) hJ.orderOf_cone
  choose w hw using fun a : Gen ε g r =>
    PresentedGroup.mk_surjective (orbifoldRels ε g α') (eQ (PresentedGroup.of a))
  have hΦ : ∀ u, PresentedGroup.mk (orbifoldRels ε g α') (FreeGroup.lift w u) =
      eQ (PresentedGroup.mk _ u) := fun u =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.mk _).comp (FreeGroup.lift w))
      (eQ.toMonoidHom.comp (PresentedGroup.mk _)) fun a => by
        simpa [PresentedGroup.of] using hw a) u
  have hdd : d' = d := by
    have := (hd' _ hΦ χ hχ).symm.trans (hd _ hΦ χ hχ)
    rw [he, mul_one, mul_one] at this
    exact Units.ext (by exact_mod_cast this)
  have hsd' : -s * d' = 1 := by
    rw [hdd, neg_mul]
    rcases Int.units_eq_one_or (s * d) with e | e
    · exact absurd e hsd
    · rw [e, neg_neg]
  obtain ⟨hb, -, σ, hσ⟩ := hrest' hsd'
  have hr : r = r' := by simpa using Fintype.card_congr σ
  refine ⟨σ, fun i => (hσ i).1, Or.inr ⟨fun i => ?_, by subst hr; dsimp only at *; omega⟩⟩
  have := (hσ i).2.1
  have := (hσ i).1
  simp only [γ] at *
  omega

/-- The shapes of flat groups, with their obstruction numbers. -/
theorem shape_of_isFlat (hI : I.IsNormal)
    (hF : IsFlat I.orientable I.genus I.mult I.twist I.obstruction) :
    (∀ i, I.mult i = 2 ∧ I.twist i = 1) ∧
      ((I.orientable = true ∧ I.genus = 1 ∧ I.card = 0 ∧ I.obstruction = 0) ∨
        (I.orientable = false ∧ I.genus = 2 ∧ I.card = 0 ∧ I.obstruction = 0) ∨
        (I.orientable = true ∧ I.genus = 0 ∧ I.card = 4 ∧ I.obstruction = -2) ∨
        (I.orientable = false ∧ I.genus = 1 ∧ I.card = 2 ∧ I.obstruction = -1)) := by
  have he := hF.euler_eq_zero hI
  obtain ⟨⟨h2, hshape⟩, -⟩ := hF
  have h1 : ∀ i, I.twist i = 1 := fun i => by
    have := hI.range i
    have := h2 i
    omega
  refine ⟨fun i => ⟨h2 i, h1 i⟩, ?_⟩
  simp only [h1, h2, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have he' : 2 * I.obstruction + I.card = 0 := by
    push_cast at he
    exact_mod_cast (by linarith : 2 * (I.obstruction : ℚ) + I.card = 0)
  rcases hshape with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
    simp only [e₁, e₂, e₃, true_and, false_and, Nat.reduceEqDiff, Bool.false_eq_true,
      Bool.true_eq_false, false_or, or_false] <;> omega

/-- **Isomorphic groups have related invariants.** -/
theorem related_of_mulEquiv (hI : I.IsNormal) (hJ : J.IsNormal) (φ : I.group ≃* J.group) :
    I.Related J := by
  rcases isFlat_or_exists_descent hI hJ φ with ⟨hF, hF'⟩ | ⟨eQ, s, heQ, hs⟩
  swap
  · exact Or.inl (sameUpToMirror_of_descent hI hJ φ heQ hs)
  obtain ⟨h, hs⟩ := shape_of_isFlat hI hF
  obtain ⟨h', hs'⟩ := shape_of_isFlat hJ hF'
  obtain ⟨ε, g, r, α, β, b⟩ := I
  obtain ⟨ε', g', r', α', β', b'⟩ := J
  dsimp only [IsNormal, group, IsFlatKlein, IsFlatPillow, Related] at *
  have hsame : ε = ε' → g = g' → r = r' → b = b' →
      SameUpToMirror ⟨ε, g, r, α, β, b⟩ ⟨ε', g', r', α', β', b'⟩ := fun h₁ h₂ h₃ h₄ => by
    subst h₃
    exact ⟨h₁, h₂, Equiv.refl _, fun i => ((h' i).1.trans (h i).1.symm),
      Or.inl ⟨fun i => ((h' i).2.trans (h i).2.symm), h₄.symm⟩⟩
  have hcomm : (∀ x y : SeifertGroup ε g α β b, x * y = y * x) ↔
      ∀ x y : SeifertGroup ε' g' α' β' b', x * y = y * x :=
    ⟨fun e x y => φ.symm.injective (by simp [e]), fun e x y => φ.injective (by simp [e])⟩
  have hhom : (∀ (f : SeifertGroup ε g α β b →* Multiplicative ℤ) x, f x = 1) ↔
      ∀ (f : SeifertGroup ε' g' α' β' b' →* Multiplicative ℤ) x, f x = 1 :=
    ⟨fun e f x => by simpa using e (f.comp φ.toMonoidHom) (φ.symm x),
      fun e f x => by simpa using e (f.comp φ.symm.toMonoidHom) (φ x)⟩
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hs' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
  case inl.inl => exact Or.inl (hsame rfl rfl rfl rfl)
  case inr.inl.inr.inl => exact Or.inl (hsame rfl rfl rfl rfl)
  case inr.inr.inl.inr.inr.inl => exact Or.inl (hsame rfl rfl rfl rfl)
  case inr.inr.inr.inr.inr.inr => exact Or.inl (hsame rfl rfl rfl rfl)
  case inr.inl.inr.inr.inl => exact Or.inr (Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, h'⟩)
  case inr.inr.inl.inr.inl => exact Or.inr (Or.inr ⟨⟨rfl, rfl, rfl, rfl, h⟩, rfl, rfl, rfl, rfl⟩)
  all_goals exfalso
  case inl.inr.inl | inl.inr.inr.inl | inl.inr.inr.inr =>
    obtain ⟨x, y, hxy⟩ := exists_noncommuting hJ (by simp)
    exact hxy (hcomm.1 (commute_iff_torus.2 rfl) x y)
  case inr.inl.inl | inr.inr.inl.inl | inr.inr.inr.inl =>
    obtain ⟨x, y, hxy⟩ := exists_noncommuting hI (by simp)
    exact hxy (hcomm.2 (commute_iff_torus.2 rfl) x y)
  case inr.inl.inr.inr.inr =>
    obtain ⟨f, x, hx⟩ := exists_hom_klein (α := α) (β := β)
    exact hx (hhom.2 (hom_eq_one_projective (fun i => (h' i).1) fun i => (h' i).2) f x)
  case inr.inr.inl.inr.inr.inr =>
    obtain ⟨f, x, hx⟩ := exists_hom_pillow (α := α) (β := β) (fun i => (h i).1) fun i => (h i).2
    exact hx (hhom.2 (hom_eq_one_projective (fun i => (h' i).1) fun i => (h' i).2) f x)
  case inr.inr.inr.inr.inl =>
    obtain ⟨f, x, hx⟩ := exists_hom_klein (α := α') (β := β')
    exact hx (hhom.1 (hom_eq_one_projective (fun i => (h i).1) fun i => (h i).2) f x)
  case inr.inr.inr.inr.inr.inl =>
    obtain ⟨f, x, hx⟩ := exists_hom_pillow (α := α') (β := β') (fun i => (h' i).1) fun i => (h' i).2
    exact hx (hhom.1 (hom_eq_one_projective (fun i => (h i).1) fun i => (h i).2) f x)

/-- **Related invariants have isomorphic groups.** -/
theorem nonempty_mulEquiv_of_related (h : I.Related J) : Nonempty (I.group ≃* J.group) := by
  obtain ⟨ε, g, r, α, β, b⟩ := I
  obtain ⟨ε', g', r', α', β', b'⟩ := J
  obtain ⟨h₁, h₂, σ, hα, hβ⟩ | ⟨⟨h₁, h₂, h₃, h₄⟩, h₁', h₂', h₃', h₄', h₅⟩ |
    ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₁', h₂', h₃', h₄'⟩ := h
  · dsimp only [group] at *
    change Fin r ≃ Fin r' at σ
    subst h₁ h₂
    obtain rfl : r = r' := by simpa using Fintype.card_congr σ
    obtain rfl : α = α' ∘ σ := funext fun i => (hα i).symm
    obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := hβ
    · obtain rfl : β = β' ∘ σ := funext fun i => (e i).symm
      exact nonempty_equiv_perm b' σ α' β'
    · obtain ⟨M, -⟩ := exists_mirrorEquiv (ε := ε) (g := g) (α := α' ∘ σ) (β := β) (b := b)
        (γ := β' ∘ σ) (c := -b - r) e rfl
      obtain ⟨P⟩ := nonempty_equiv_perm (ε := ε) (g := g) (-b - r) σ α' β'
      exact ⟨M.trans P⟩
  · dsimp only at *
    subst h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
    exact nonempty_equiv_klein_pillow (fun i => (h₅ i).1) fun i => (h₅ i).2
  · dsimp only at *
    subst h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
    obtain ⟨e⟩ := nonempty_equiv_klein_pillow (α := α') (β := β') (fun i => (h₅ i).1)
      fun i => (h₅ i).2
    exact ⟨e.symm⟩

/-- **The classification of closed Seifert groups.** -/
theorem nonempty_mulEquiv_iff (hI : I.IsNormal) (hJ : J.IsNormal) :
    Nonempty (I.group ≃* J.group) ↔ I.Related J :=
  ⟨fun ⟨φ⟩ => related_of_mulEquiv hI hJ φ, nonempty_mulEquiv_of_related⟩

end Invariants

end LowDimensionalTopology.ClosedFibred
