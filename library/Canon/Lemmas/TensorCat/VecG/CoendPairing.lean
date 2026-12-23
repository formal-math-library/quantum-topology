import Canon.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.VecG.CoendPairingForm

/-!
# The pairing of the coend in graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle `ζ = (ω, c)`, the coend
`F = ∫^X X ⊗ X∨` of the braided category `VecG k ω` has the basis `e_g`, `g ∈ G`, in degree
`1`.  Its pairing is `e_g ⊗ e_h ↦ c(g⁻¹, h) c(h, g⁻¹)` up to the scalars of the evaluations,
and the twist `c(g, g)` induces on it the diagonal endomorphism `e_g ↦ c(g, g) e_g`.

* `TensorCat.VecG.mat_coendPairingTangle`: the entries of the morphism
  `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)`.
* `TensorCat.VecG.coendPairing`, `TensorCat.VecG.isPairingOfCoend_coendPairing`: the pairing.
* `TensorCat.VecG.isPairingCokernel_id`: when the matrix of the pairing has trivial
  kernel, the annihilator is zero and the quotient is the coend itself.
* `TensorCat.VecG.isPairingCokernel_coendSum`: when all the values of the pairing are
  `1`, the quotient is the unit object.
* `TensorCat.VecG.coendTwist`, `TensorCat.VecG.coendι_comp_coendTwist`: the endomorphism of the
  coend induced by the twist.
* `TensorCat.VecG.braid_self_eq_of_coendTwist_comp`: when all the values of the pairing are
  `1` and this endomorphism descends to the quotient, the twist is constant.
-/

universe u

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The entries of the morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)`: it sends
`a ⊗ a* ⊗ b ⊗ b*` to the value of the pairing at the degrees of `a` and `b`, and the other
basis vectors to zero. -/
theorem mat_coendPairingTangle (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (p : (X.ι × X.ι) × (Y.ι × Y.ι)) (u : PUnit) :
    mat (coendPairingTangle X Y) p u =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then (pairingScalar ζ (X.deg p.1.1) (Y.deg p.2.1) : k)
      else 0 := by
  rw [← mat_linkedEvaluation ζ X Y p u]
  simp only [coendPairingTangle, linkedEvaluation]

variable [Fintype G] [DecidableEq G]

/-- The morphism `coendPairing ζ` is the pairing of the coend of graded vector spaces. -/
theorem isPairingOfCoend_coendPairing :
    IsPairingOfCoend (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ) := by
  refine ⟨isDualCoend_coendObj, fun X Y => ?_⟩
  rw [Functor.LaxMonoidal.id_μ, Functor.OplaxMonoidal.id_η, Category.id_comp, Category.comp_id,
    Functor.id_map]
  exact tensorHom_coendι_comp_coendPairing ζ X Y

/-- The entries of a morphism out of the coend composed with `i_L`. -/
theorem mat_coendι_comp {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (h : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z)
    (L : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (a b : L.ι) (z : Z.ι) :
    mat (coendι L ≫ h) ((a, b) : L.ι × L.ι) z = if b = a then mat h (L.deg a) z else 0 := by
  rw [mat_comp_apply]
  change ∑ g' : G, _ = _
  rw [Finset.sum_eq_single (L.deg a)]
  · rw [mat_coendι]
    by_cases hab : b = a
    · subst hab
      simp
    · rw [if_neg hab, if_neg fun h' => hab h'.1.symm, zero_mul]
  · intro g' _ hg'
    rw [mat_coendι, if_neg fun h' => hg' h'.2.symm, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-! ### A pairing with trivial kernel -/

/-- When the matrix of the pairing has trivial kernel, the annihilator of the pairing is zero
and the quotient of the coend by it is the coend itself. -/
theorem isPairingCokernel_id
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0) :
    IsPairingCokernel (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ)
      (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ))) := by
  refine ⟨isPairingOfCoend_coendPairing ζ, Obj.of k (mulAbelianCocycles₃.toCocycle ζ) PEmpty
    PEmpty.elim, 0, ⟨⟨fun a b _ => hom_ext fun _ j => j.elim⟩, ?_, fun K' j _ hj => ⟨0, ?_⟩⟩,
    by rw [zero_comp], ⟨CokernelCofork.IsColimit.ofId _ rfl⟩⟩
  · rw [MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · rw [zero_comp, eq_zero_of_whiskerRight_comp_coendPairing ζ hnd j hj]

/-! ### A pairing with all values `1` -/

variable (k) in
/-- The morphism from the coend to the unit object that sends every basis vector to the basis
vector of the unit object. -/
def coendSum : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
    𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  ofMat (Matrix.of fun (_ : G) (_ : PUnit) => (1 : k)) (fun _ _ h => absurd rfl h)

theorem mat_coendSum (g : G) (u : PUnit) : mat (coendSum k ζ) g u = 1 := rfl

variable (k) in
/-- The morphism to the coend whose components are the differences `e_g - e_1` of basis
vectors, for `g ≠ 1`. -/
def coendDiff : Obj.of k (mulAbelianCocycles₃.toCocycle ζ) {g : G // g ≠ 1} (fun _ => 1) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  ofMat (Matrix.of fun (a : {g : G // g ≠ 1}) (g : G) =>
    (if g = a.1 then (1 : k) else 0) - if g = 1 then 1 else 0) (fun _ _ h => absurd rfl h)

theorem mat_coendDiff (a : {g : G // g ≠ 1}) (g : G) :
    mat (coendDiff k ζ) a g = (if g = a.1 then (1 : k) else 0) - if g = 1 then 1 else 0 := rfl

theorem sum_mat_coendDiff (a : {g : G // g ≠ 1}) : ∑ g : G, mat (coendDiff k ζ) a g = 0 := by
  simp [mat_coendDiff, Finset.sum_sub_distrib]

theorem mat_comp_coendDiff {W : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (l : W ⟶ Obj.of k (mulAbelianCocycles₃.toCocycle ζ) {g : G // g ≠ 1} (fun _ => 1))
    (w : W.ι) (a : {g : G // g ≠ 1}) : mat (l ≫ coendDiff k ζ) w a.1 = mat l w a := by
  rw [mat_comp_apply]
  change ∑ x : {g : G // g ≠ 1}, _ = _
  rw [Finset.sum_eq_single a]
  · rw [mat_coendDiff, if_pos rfl, if_neg a.2, sub_zero, mul_one]
  · intro x _ hx
    rw [mat_coendDiff, if_neg fun h => hx (Subtype.ext h.symm), if_neg a.2, sub_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mat_coendDiff_comp {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (t : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z) (a : {g : G // g ≠ 1}) (z : Z.ι) :
    mat (coendDiff k ζ ≫ t) a z = mat t a.1 z - mat t 1 z := by
  rw [mat_comp_apply]
  change ∑ x : G, _ = _
  simp only [mat_coendDiff, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem coendDiff_comp_coendSum : coendDiff k ζ ≫ coendSum k ζ = 0 := by
  apply hom_ext
  intro a u
  rw [mat_coendDiff_comp, mat_coendSum, mat_coendSum, sub_self]
  rfl

/-- When all the values of the pairing are `1`, the annihilator of the pairing consists of the
vectors whose coordinates add up to zero, and the quotient of the coend by it is the unit
object, with the sum of the coordinates as the projection. -/
theorem isPairingCokernel_coendSum (hβ : ∀ g h, pairingScalar ζ g h = 1) :
    IsPairingCokernel (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ) (coendSum k ζ) := by
  have hkill : ∀ {K : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
      (j : K ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (a : K.ι) (h : G) (u : PUnit),
      mat (j ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ) (a, h) u =
        ∑ g : G, mat j a g := by
    intro K j a h u
    rw [mat_whiskerRight_comp_coendPairing]
    exact Finset.sum_congr rfl fun g _ => by rw [hβ, Units.val_one, mul_one]
  refine ⟨isPairingOfCoend_coendPairing ζ, _, coendDiff k ζ, ⟨⟨fun s t hst => ?_⟩, ?_,
    fun K' j _ hj => ?_⟩, coendDiff_comp_coendSum ζ, ⟨CokernelCofork.IsColimit.ofπ _ _
      (fun {Z'} g' _ => ofMat (Matrix.of fun (_ : PUnit) (z : Z'.ι) => mat g' 1 z)
        (fun _ z h => mat_eq_zero g' h)) (fun {Z'} g' eq' => ?_)
      (fun {Z'} g' eq' m hm => ?_)⟩⟩
  · apply hom_ext
    intro w a
    rw [← mat_comp_coendDiff ζ s w a, ← mat_comp_coendDiff ζ t w a, hst]
  · apply hom_ext
    rintro ⟨a, h⟩ u
    rw [hkill, sum_mat_coendDiff]
    rfl
  · have hsum : ∀ a : K'.ι, ∑ g : G, mat j a g = 0 := fun a => by
      rw [← hkill j a 1 PUnit.unit, hj]
      rfl
    refine ⟨ofMat (Matrix.of fun (a : K'.ι) (x : {g : G // g ≠ 1}) => mat j a x.1)
      (fun a x h => mat_eq_zero j h), ?_⟩
    apply hom_ext
    intro a g
    by_cases hg : g = 1
    · subst hg
      rw [mat_comp_apply]
      change ∑ x : {g : G // g ≠ 1}, mat j a x.1 * mat (coendDiff k ζ) x 1 = _
      have h1 : ∀ x : {g : G // g ≠ 1}, mat j a x.1 * mat (coendDiff k ζ) x 1 = -mat j a x.1 := by
        intro x
        rw [mat_coendDiff, if_neg fun h => x.2 h.symm, if_pos rfl, zero_sub, mul_neg, mul_one]
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_neg_distrib]
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun g => mat j a g) 1
      rw [hsum a] at h2
      linear_combination h2
    · exact mat_comp_coendDiff ζ _ a ⟨g, hg⟩
  · apply hom_ext
    intro g z
    rw [mat_comp_apply]
    change ∑ _u : PUnit, (1 : k) * mat g' 1 z = _
    rw [Fintype.sum_unique, one_mul]
    by_cases hg : g = 1
    · rw [hg]
    · have h : mat (coendDiff k ζ ≫ g') (⟨g, hg⟩ : {g : G // g ≠ 1}) z = 0 := by
        rw [eq']
        rfl
      rw [mat_coendDiff_comp] at h
      exact (sub_eq_zero.1 h).symm
  · apply hom_ext
    intro u z
    have h : mat (coendSum k ζ ≫ m) (1 : G) z = mat g' (1 : G) z := by
      rw [← hm]
    rw [mat_comp_apply] at h
    change ∑ _u : PUnit, (1 : k) * mat m PUnit.unit z = _ at h
    rw [Fintype.sum_unique, one_mul] at h
    exact h

/-! ### The endomorphism of the coend induced by the twist -/

/-- The endomorphism of the coend induced by the twist `c(g, g)`: the basis vector `e_g` goes
to `c(g, g) e_g`. -/
def coendTwist : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  mono (Equiv.refl G) (Obj.DegPreserving.refl _) (fun g => (ζ.1.2 g g : k))

theorem mat_coendTwist (g h : G) :
    mat (coendTwist ζ) g h = if g = h then (ζ.1.2 g g : k) else 0 := rfl

/-- The endomorphism `coendTwist ζ` of the coend is compatible with the morphisms `i_L` via
the twist of `L`. -/
theorem coendι_comp_coendTwist (L : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendι L ≫ coendTwist ζ =
      (twist ζ).hom.app L ▷ (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫ coendι L := by
  have h : (twist ζ).hom.app L = mono (Equiv.refl L.ι) (Obj.DegPreserving.refl L)
      (fun i => (ζ.1.2 (L.deg i) (L.deg i) : k)) := rfl
  rw [h, mono_whiskerRight]
  apply hom_ext
  rintro ⟨x, x'⟩ g
  rw [coendTwist, mat_comp_mono, mat_mono_comp]
  change (if x = x' ∧ L.deg x = g then (1 : k) else 0) * (ζ.1.2 g g : k) =
    (ζ.1.2 (L.deg x) (L.deg x) : k) * if x = x' ∧ L.deg x = g then 1 else 0
  by_cases hx : x = x' ∧ L.deg x = g
  · rw [if_pos hx, one_mul, mul_one, hx.2]
  · rw [if_neg hx, zero_mul, mul_zero]

/-- A morphism out of the coend is determined by its composites with the morphisms `i_L` of
the simple objects. -/
theorem coendObj_hom_ext {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {h h' : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z}
    (H : ∀ g : G, coendι (single k (mulAbelianCocycles₃.toCocycle ζ) g) ≫ h =
      coendι (single k (mulAbelianCocycles₃.toCocycle ζ) g) ≫ h') : h = h' := by
  apply hom_ext
  intro g z
  have h1 := mat_coendι_comp ζ h (single k (mulAbelianCocycles₃.toCocycle ζ) g) PUnit.unit
    PUnit.unit z
  have h2 := mat_coendι_comp ζ h' (single k (mulAbelianCocycles₃.toCocycle ζ) g) PUnit.unit
    PUnit.unit z
  rw [if_pos rfl] at h1 h2
  rw [H g] at h1
  exact h1.symm.trans h2

/-- The endomorphism `coendTwist ζ` is the only endomorphism of the coend compatible with the
morphisms `i_L` via the twist. -/
theorem eq_coendTwist {N : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)}
    (hN : ∀ L : VecG k (mulAbelianCocycles₃.toCocycle ζ), coendι L ≫ N =
      (twist ζ).hom.app L ▷ (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫ coendι L) :
    N = coendTwist ζ :=
  coendObj_hom_ext ζ fun _ => (hN _).trans (coendι_comp_coendTwist ζ _).symm

variable (k) in
/-- The morphism from the unit object to the coend that picks the basis vector `e_g`. -/
def coendBasis (g : G) : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  ofMat (Matrix.of fun (_ : PUnit) (x : G) => if x = g then (1 : k) else 0)
    (fun _ _ h => absurd rfl h)

theorem mat_coendBasis (g : G) (u : PUnit) (x : G) :
    mat (coendBasis k ζ g) u x = if x = g then 1 else 0 := rfl

theorem mat_coendBasis_comp {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)} (g : G)
    (t : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z) (u : PUnit) (z : Z.ι) :
    mat (coendBasis k ζ g ≫ t) u z = mat t g z := by
  rw [mat_comp_apply]
  change ∑ x : G, _ = _
  simp only [mat_coendBasis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem coendBasis_comp_coendTwist (g : G) :
    coendBasis k ζ g ≫ coendTwist ζ = (ζ.1.2 g g : k) • coendBasis k ζ g := by
  apply hom_ext
  intro u x
  rw [mat_coendBasis_comp, mat_coendTwist, mat_smul, Matrix.smul_apply, mat_coendBasis]
  by_cases hx : x = g
  · subst hx
    simp
  · rw [if_neg fun h => hx h.symm, if_neg hx, smul_zero]

/-- When all the values of the pairing are `1` and the endomorphism of the coend induced by
the twist `c(g, g)` descends to the quotient of the coend by the annihilator of the pairing,
the twist is constant. -/
theorem braid_self_eq_of_coendTwist_comp [IsDomain k] (hβ : ∀ g h, pairingScalar ζ g h = 1)
    {f : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {π : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ f}
    (hπ : IsPairingCokernel (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ) π)
    {T : f ⟶ f} (hT : coendTwist ζ ≫ π = π ≫ T) (g : G) : ζ.1.2 g g = ζ.1.2 1 1 := by
  have hkill : ∀ {K : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
      (j : K ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (a : K.ι) (h : G) (u : PUnit),
      mat (j ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ) (a, h) u =
        ∑ g : G, mat j a g := by
    intro K j a h u
    rw [mat_whiskerRight_comp_coendPairing]
    exact Finset.sum_congr rfl fun g _ => by rw [hβ, Units.val_one, mul_one]
  -- all the basis vectors have the same image in the quotient
  have hsame : ∀ x : G, coendBasis k ζ x ≫ π = coendBasis k ζ 1 ≫ π := by
    intro x
    by_cases hx : x = 1
    · rw [hx]
    · have hmono : Mono (coendBasis k ζ x - coendBasis k ζ 1) := by
        refine ⟨fun s t hst => hom_ext fun w u => ?_⟩
        obtain ⟨⟩ := u
        have h1 : ∀ r : _ ⟶ 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)),
            mat (r ≫ (coendBasis k ζ x - coendBasis k ζ 1)) w x = mat r w PUnit.unit := by
          intro r
          rw [mat_comp_apply]
          change ∑ _u : PUnit, mat r w PUnit.unit *
            (mat (coendBasis k ζ x) PUnit.unit x - mat (coendBasis k ζ 1) PUnit.unit x) = _
          rw [Fintype.sum_unique, mat_coendBasis, mat_coendBasis, if_pos rfl, if_neg hx,
            sub_zero, mul_one]
        rw [← h1 s, ← h1 t, hst]
      have hzero : (coendBasis k ζ x - coendBasis k ζ 1) ▷
          coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ = 0 := by
        apply hom_ext
        rintro ⟨u, h⟩ v
        rw [hkill]
        change ∑ y : G, (mat (coendBasis k ζ x) u y - mat (coendBasis k ζ 1) u y) = _
        simp only [mat_coendBasis, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, sub_self]
        rfl
      have h := hπ.comp_eq_zero _ hzero
      rw [Preadditive.sub_comp, sub_eq_zero] at h
      exact h
  -- the common image is not zero
  have hne : coendBasis k ζ 1 ≫ π ≠ 0 := by
    intro h0
    have hπ0 : π = 0 := by
      apply hom_ext
      intro x z
      rw [← mat_coendBasis_comp ζ x π PUnit.unit z, hsame x, h0]
      rfl
    obtain ⟨-, K, incl, hann, w, ⟨hc⟩⟩ := hπ
    have hincl : incl ≫ coendSum k ζ = 0 := by
      apply hom_ext
      intro a u
      rw [mat_comp_apply]
      change ∑ y : G, mat incl a y * (1 : k) = _
      simp only [mul_one]
      rw [← hkill incl a 1 PUnit.unit, hann.2.1]
      rfl
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc (coendSum k ζ) hincl
    have hl' : π ≫ l = coendSum k ζ := hl
    rw [hπ0, zero_comp] at hl'
    have h1 : mat (coendSum k ζ) 1 PUnit.unit = (0 : k) := by
      rw [← hl']
      rfl
    rw [mat_coendSum] at h1
    exact one_ne_zero h1
  -- compare the two composites
  have h1 : (ζ.1.2 g g : k) • (coendBasis k ζ 1 ≫ π) =
      (ζ.1.2 1 1 : k) • (coendBasis k ζ 1 ≫ π) := by
    calc (ζ.1.2 g g : k) • (coendBasis k ζ 1 ≫ π)
        = (coendBasis k ζ g ≫ coendTwist ζ) ≫ π := by
          rw [coendBasis_comp_coendTwist, Linear.smul_comp, hsame g]
      _ = (coendBasis k ζ 1 ≫ coendTwist ζ) ≫ π := by
          rw [Category.assoc, hT, ← Category.assoc, hsame g, Category.assoc, ← hT,
            ← Category.assoc]
      _ = (ζ.1.2 1 1 : k) • (coendBasis k ζ 1 ≫ π) := by
          rw [coendBasis_comp_coendTwist, Linear.smul_comp]
  obtain ⟨u, z, hz⟩ : ∃ u z, mat (coendBasis k ζ 1 ≫ π) u z ≠ 0 := by
    by_contra hall
    exact hne (hom_ext fun u z => by
      by_contra h
      exact hall ⟨u, z, h⟩)
  have h2 : (ζ.1.2 g g : k) * mat (coendBasis k ζ 1 ≫ π) u z =
      (ζ.1.2 1 1 : k) * mat (coendBasis k ζ 1 ≫ π) u z := by
    have := congrArg (fun φ => mat φ u z) h1
    simpa [mat_smul] using this
  have h3 := mul_right_cancel₀ hz h2
  exact Units.ext h3

end VecG

end TensorCat
