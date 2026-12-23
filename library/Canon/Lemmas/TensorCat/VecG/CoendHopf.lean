import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.DualCoend
import Canon.TensorCat.DualCoendMul
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# The Hopf algebra structure of the coend of graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle with trivial associator, the coend
`F = ∫^X X ⊗ X∨` of graded vector spaces is the group algebra of `G`, all in degree `1`:
`e_g e_h = e_{gh}`, `Δ e_g = e_g ⊗ e_g`, counit `1` and antipode `e_g ↦ e_{g⁻¹}`.  More generally
every `s ∈ G` gives a Hopf algebra on the same object, the group algebra of `G` with the group
law `(g, h) ↦ g h s⁻¹`, of unit `e_s`; it is the one of the coend only for `s = 1`.

* `TensorCat.VecG.smap`: the morphism that sends a basis vector `a` to `s a` times `f a`.
* `TensorCat.VecG.coendHopfObj`: the Hopf algebra of the shift `s`.
* `TensorCat.VecG.tensorHom_coendι_comp_shiftMul`, `TensorCat.VecG.coendι_comp_sumCounit`,
  `TensorCat.VecG.coendι_comp_diagComul`: for `s = 1` the product, the counit and the coproduct
  are those of the coend.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology
open scoped MonObj ComonObj

namespace TensorCat

namespace VecG

/-- Tensoring graded vector spaces with an object on the left is a left adjoint. -/
instance isLeftAdjoint_tensorLeft {k : Type u} [CommRing k] {G : Type} [Group G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} (X : VecG k ω) : (tensorLeft X).IsLeftAdjoint :=
  (tensorLeftAdjunction (ᘁX : VecG k ω) X).isLeftAdjoint

/-- Tensoring graded vector spaces with an object on the right is a left adjoint. -/
instance isLeftAdjoint_tensorRight {k : Type u} [CommRing k] {G : Type} [Group G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} (X : VecG k ω) : (tensorRight X).IsLeftAdjoint :=
  (tensorRightAdjunction X (Xᘁ : VecG k ω)).isLeftAdjoint

section SMap

variable {k : Type u} [CommRing k] {G : Type} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

open Classical in
/-- The morphism that sends the basis vector `a` to `s a` times the basis vector `f a`, where
`f` keeps the degree of the basis vectors with `s a ≠ 0`. -/
noncomputable def smap {X Y : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k)
    (h : ∀ a, s a ≠ 0 → Y.deg (f a) = X.deg a) : X ⟶ Y :=
  ofMat (Matrix.of fun a b => if f a = b then s a else 0) (by
    intro a b hab
    simp only [Matrix.of_apply]
    split_ifs with hf
    · by_contra hs
      exact hab (hf ▸ (h a hs).symm)
    · rfl)

open Classical in
theorem mat_smap {X Y : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k)
    (h : ∀ a, s a ≠ 0 → Y.deg (f a) = X.deg a) (a : X.ι) (b : Y.ι) :
    mat (smap f s h) a b = if f a = b then s a else 0 := rfl

theorem smap_congr {X Y : VecG k ω} {f f' : X.ι → Y.ι} {s s' : X.ι → k} {h h'}
    (hs : ∀ a, s a = s' a) (hf : ∀ a, s a ≠ 0 → f a = f' a) : smap f s h = smap f' s' h' := by
  apply hom_ext
  intro a b
  rw [mat_smap, mat_smap, ← hs]
  by_cases h0 : s a = 0
  · simp [h0]
  · rw [hf a h0]

theorem smap_comp {X Y Z : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k) (h) (g : Y.ι → Z.ι)
    (t : Y.ι → k) (h') :
    smap f s h ≫ smap g t h' = smap (fun a => g (f a)) (fun a => s a * t (f a)) (fun a ha => by
      rw [h' _ (right_ne_zero_of_mul ha), h _ (left_ne_zero_of_mul ha)]) := by
  apply hom_ext
  intro a c
  rw [mat_comp_apply, mat_smap, Finset.sum_eq_single (f a)]
  · rw [mat_smap, mat_smap, if_pos rfl]
    split_ifs <;> simp
  · intro b _ hb
    rw [mat_smap, if_neg (Ne.symm hb), zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

theorem mat_smap_comp {X Y Z : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k) (h) (g : Y ⟶ Z)
    (a : X.ι) (c : Z.ι) : mat (smap f s h ≫ g) a c = s a * mat g (f a) c := by
  rw [mat_comp_apply, Finset.sum_eq_single (f a)]
  · rw [mat_smap, if_pos rfl]
  · intro b _ hb
    rw [mat_smap, if_neg (Ne.symm hb), zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

theorem smap_tensorHom {X Y X' Y' : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k) (h) (f' : X'.ι → Y'.ι)
    (s' : X'.ι → k) (h') :
    smap f s h ⊗ₘ smap f' s' h' = smap (X := X ⊗ X') (Y := Y ⊗ Y')
      (fun p : X.ι × X'.ι => (f p.1, f' p.2)) (fun p : X.ι × X'.ι => s p.1 * s' p.2)
      (fun p hp => by
        rw [tensor_deg, tensor_deg]
        exact congrArg₂ (· * ·) (h _ (left_ne_zero_of_mul hp)) (h' _ (right_ne_zero_of_mul hp))) := by
  apply hom_ext
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  rw [mat_tensorHom, mat_smap, mat_smap, mat_smap]
  by_cases h1 : f a = b
  · by_cases h2 : f' a' = b'
    · simp [h1, h2]
    · rw [if_neg h2, mul_zero, if_neg fun e => h2 (congrArg Prod.snd e)]
  · rw [if_neg h1, zero_mul, if_neg fun e => h1 (congrArg Prod.fst e)]

theorem id_eq_smap (X : VecG k ω) : 𝟙 X = smap id (fun _ => 1) (fun _ _ => rfl) := by
  apply hom_ext
  intro a b
  rw [mat_id_apply, mat_smap]
  by_cases h : a = b <;> simp [h]

theorem mono_eq_smap {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) : mono e he s = smap e s (fun a _ => he a) := by
  apply hom_ext
  intro a b
  rw [mat_mono_apply, mat_smap]

theorem smap_whiskerRight {X Y : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k) (h) (W : VecG k ω) :
    smap f s h ▷ W = smap (X := X ⊗ W) (Y := Y ⊗ W)
      (fun p : X.ι × W.ι => (f p.1, p.2)) (fun p : X.ι × W.ι => s p.1)
      (fun p hp => by rw [tensor_deg, tensor_deg, h _ hp]) := by
  rw [← tensorHom_id, id_eq_smap, smap_tensorHom]
  exact smap_congr (fun _ => mul_one _) (fun _ _ => rfl)

theorem whiskerLeft_smap (W : VecG k ω) {X Y : VecG k ω} (f : X.ι → Y.ι) (s : X.ι → k) (h) :
    W ◁ smap f s h = smap (X := W ⊗ X) (Y := W ⊗ Y)
      (fun p : W.ι × X.ι => (p.1, f p.2)) (fun p : W.ι × X.ι => s p.2)
      (fun p hp => by rw [tensor_deg, tensor_deg, h _ hp]) := by
  rw [← id_tensorHom, id_eq_smap, smap_tensorHom]
  exact smap_congr (fun _ => one_mul _) (fun _ _ => rfl)

end SMap

section Coend

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G]
  (ζ : mulAbelianCocycles₃ G kˣ)

section Trivial

variable (h1 : ∀ a b c, ζ.1.1 a b c = 1)

include h1

theorem cocycle_eq_one (a b c : G) : (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1 := h1 a b c

theorem braid_one_right_eq_one (a : G) : ζ.1.2 a 1 = 1 := by
  rw [(ζ.2 : IsAbelianMulCocycle₃ ζ.1.1 ζ.1.2).braid_one_right, h1, h1, one_mul]

theorem evLScalar_eq_one (g : G) : evLScalar (mulAbelianCocycles₃.toCocycle ζ) g = 1 := by
  simp [evLScalar, cocycle_eq_one ζ h1]

theorem mat_evL_of_trivial (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (a b : X.ι)
    (u : PUnit) : mat (evL X) (a, b) u = if a = b then 1 else 0 := by
  rw [mat_evL, evLScalar_eq_one ζ h1]
  rfl

omit h1 in
theorem evL_eq_smap_aux {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)} [DecidableEq X.ι]
    (p : X.ι × X.ι) (hp : (if p.1 = p.2 then (1 : k) else 0) ≠ 0) :
    (1 : G) = X.deg p.1 * (X.deg p.2)⁻¹ := by
  by_cases h : p.1 = p.2
  · rw [h, mul_inv_cancel]
  · exact absurd (if_neg h) hp

theorem evL_eq_smap (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) [DecidableEq X.ι] :
    evL X = smap (X := X ⊗ dual X) (Y := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun _ => PUnit.unit) (fun p : X.ι × X.ι => if p.1 = p.2 then 1 else 0)
      (fun p hp => evL_eq_smap_aux ζ p hp) := by
  apply hom_ext
  rintro ⟨a, b⟩ u
  obtain ⟨⟩ := u
  rw [mat_smap, if_pos rfl]
  exact (mat_evL_of_trivial ζ h1 X a b _).trans (by congr)

/-- The identification `M∨ ⊗ L∨ ⟶ (L ⊗ M)∨` exchanges the two basis vectors. -/
theorem mat_leftDualTensorIso_inv (L M : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (p : M.ι × L.ι) (q : L.ι × M.ι) :
    mat (X := dual M ⊗ dual L) (Y := dual (L ⊗ M)) (leftDualTensorIso L M).inv p q =
      if (p.2, p.1) = q then 1 else 0 := by
  obtain ⟨m, l⟩ := p
  obtain ⟨l', m'⟩ := q
  set t : dual M ⊗ dual L ⟶ dual (L ⊗ M) := (leftDualTensorIso L M).inv with ht
  have h := @leftAdjointMate_comp_evaluation (VecG k (mulAbelianCocycles₃.toCocycle ζ)) _ _
    (L ⊗ M) (L ⊗ M) (instHasLeftDual (L ⊗ M))
    (@HasLeftDual.mk _ _ _ _ ((ᘁM : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⊗ (ᘁL : VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      ExactPairing.tensor) (𝟙 _)
  have h' : (L ⊗ M) ◁ t ≫ evL (L ⊗ M) =
      (α_ L M (dual M ⊗ dual L)).hom ≫ L ◁ (α_ M (dual M) (dual L)).inv ≫
        L ◁ (evL M ▷ dual L) ≫ L ◁ (λ_ (dual L)).hom ≫ evL L := by
    refine h.trans ?_
    rw [id_whiskerRight, Category.id_comp]
    change (𝟙 _ ⊗≫ L ◁ (evL M ▷ dual L) ⊗≫ evL L) = _
    monoidal
  simp only [evL_eq_smap ζ h1, associator_hom_eq, associator_inv_eq, leftUnitor_hom_eq,
    mono_eq_smap, whiskerLeft_smap, smap_whiskerRight, smap_comp] at h'
  have e := congrArg (fun φ => mat φ (((l', m'), (m, l)) : (L.ι × M.ι) × (M.ι × L.ι)) PUnit.unit) h'
  replace e : mat ((L ⊗ M) ◁ t ≫ smap (X := (L ⊗ M) ⊗ dual (L ⊗ M))
      (Y := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (fun _ => PUnit.unit)
      (fun p : (L.ι × M.ι) × (L.ι × M.ι) => if p.1 = p.2 then 1 else 0)
      (fun p hp => evL_eq_smap_aux ζ p hp)) ((l', m'), (m, l)) PUnit.unit = _ := e
  have hl : mat ((L ⊗ M) ◁ t ≫ smap (X := (L ⊗ M) ⊗ dual (L ⊗ M))
      (Y := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (fun _ => PUnit.unit)
      (fun p : (L.ι × M.ι) × (L.ι × M.ι) => if p.1 = p.2 then 1 else 0)
      (fun p hp => evL_eq_smap_aux ζ p hp)) ((l', m'), (m, l)) PUnit.unit =
      mat t (m, l) (l', m') := by
    refine (mat_comp_apply _ _ _ _).trans ((Finset.sum_eq_single
      (((l', m'), (l', m')) : (L.ι × M.ι) × (L.ι × M.ι)) ?_ ?_).trans ?_)
    · rintro ⟨x, y⟩ _ hne
      rw [mat_whiskerLeft, mat_smap, if_pos rfl]
      by_cases e1 : (l', m') = x
      · by_cases e2 : x = y
        · exact absurd (by rw [← e2, ← e1]) hne
        · exact (congrArg _ (if_neg e2)).trans (mul_zero _)
      · exact (congrArg (· * _) (if_neg e1)).trans (zero_mul _)
    · intro hc
      exact absurd (Finset.mem_univ _) hc
    · rw [mat_whiskerLeft, if_pos rfl, mat_smap, if_pos rfl, if_pos rfl, mul_one]
  refine hl.symm.trans (e.trans ?_)
  rw [mat_smap, if_pos rfl]
  change (_ : k) * (_ * ((if m' = m then (1 : k) else 0) * (_ * if l' = l then (1 : k) else 0))) =
    if (l, m) = (l', m') then (1 : k) else 0
  simp only [cocycle_eq_one ζ h1, inv_one, Units.val_one, one_mul]
  by_cases e1 : m' = m
  · by_cases e2 : l' = l
    · rw [if_pos e1, if_pos e2, if_pos (by rw [e1, e2]), one_mul]
    · rw [if_neg e2, mul_zero, if_neg fun h => e2 (congrArg Prod.fst h).symm]
  · rw [if_neg e1, zero_mul, if_neg fun h => e1 (congrArg Prod.snd h).symm]


theorem leftDualTensorIso_inv_eq (L M : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (leftDualTensorIso L M).inv = smap (X := dual M ⊗ dual L) (Y := dual (L ⊗ M))
      (fun p : M.ι × L.ι => (p.2, p.1)) (fun _ => 1) (fun p _ => by
        change (L.deg p.2 * M.deg p.1)⁻¹ = (M.deg p.1)⁻¹ * (L.deg p.2)⁻¹
        rw [mul_inv_rev]) := by
  apply hom_ext
  intro p q
  rw [mat_smap]
  exact (mat_leftDualTensorIso_inv ζ h1 L M p q).trans (by split_ifs <;> rfl)

end Trivial

variable [Fintype G] [DecidableEq G]

theorem coendι_eq_smap (L : VecG k (mulAbelianCocycles₃.toCocycle ζ)) [DecidableEq L.ι] :
    coendι L = smap (X := L ⊗ dual L) (Y := coendObj k (mulAbelianCocycles₃.toCocycle ζ))
      (fun p : L.ι × L.ι => L.deg p.1) (fun p : L.ι × L.ι => if p.1 = p.2 then 1 else 0)
      (fun p hp => by
        by_cases h : p.1 = p.2
        · rw [tensor_deg, h]
          exact (mul_inv_cancel _).symm
        · exact absurd (if_neg h) hp) := by
  apply hom_ext
  intro p g
  rw [mat_smap]
  refine (mat_coendι L p g).trans ?_
  by_cases h : p.1 = p.2 <;> by_cases h' : L.deg p.1 = g <;> simp [h, h']

/-- A morphism out of `F ⊗ F` is determined by its composites with `i_X ⊗ i_Y`. -/
theorem coendι_tensorHom_jointly_epi {Z : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (a b : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z)
    (h : ∀ X Y, (coendι X ⊗ₘ coendι Y) ≫ a = (coendι X ⊗ₘ coendι Y) ≫ b) : a = b := by
  classical
  apply hom_ext
  rintro ⟨g, g'⟩ z
  have e := congrArg (fun φ => mat φ (((PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit)) :
    (PUnit × PUnit) × (PUnit × PUnit)) z)
    (h (single k (mulAbelianCocycles₃.toCocycle ζ) g)
      (single k (mulAbelianCocycles₃.toCocycle ζ) g'))
  simp only [coendι_eq_smap, smap_tensorHom] at e
  have e' := ((mat_smap_comp _ _ _ a _ z).symm.trans e).trans (mat_smap_comp _ _ _ b _ z)
  simp only [if_true, one_mul] at e'
  exact e'

omit [Fintype G] [DecidableEq G] in
theorem comul_deg_aux {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)} [DecidableEq X.ι]
    (p : X.ι × X.ι) (hp : (if p.1 = p.2 then (1 : k) else 0) * 1 ≠ 0) :
    (1 : G) * 1 = X.deg p.1 * (X.deg p.2)⁻¹ := by
  by_cases h : p.1 = p.2
  · rw [h, mul_inv_cancel, one_mul]
  · rw [if_neg h, zero_mul] at hp
    exact absurd rfl hp

omit [Fintype G] [DecidableEq G] in
theorem tensorHom_deg_aux {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)} [DecidableEq X.ι]
    (p : (X.ι × X.ι) × (X.ι × X.ι))
    (hp : (if p.1.1 = p.1.2 then (1 : k) else 0) * (if p.2.1 = p.2.2 then 1 else 0) ≠ 0) :
    (1 : G) * 1 = X.deg p.1.1 * (X.deg p.1.2)⁻¹ * (X.deg p.2.1 * (X.deg p.2.2)⁻¹) := by
  by_cases h : p.1.1 = p.1.2
  · by_cases h' : p.2.1 = p.2.2
    · rw [h, h', mul_inv_cancel, mul_inv_cancel]
    · rw [if_neg h', mul_zero] at hp
      exact absurd rfl hp
  · rw [if_neg h, zero_mul] at hp
    exact absurd rfl hp

omit [Fintype G] [DecidableEq G] in
/-- The entries of `X ⊗ coev ⊗ X∨` for a trivial associator. -/
theorem mat_coendComulLeg (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) [DecidableEq X.ι] (a b : X.ι)
    (r : (X.ι × X.ι) × (X.ι × X.ι)) :
    mat ((ρ_ X).inv ▷ dual X ≫ (X ◁ coevL X) ▷ dual X ≫ (α_ X (dual X) X).inv ▷ dual X ≫
      (α_ (X ⊗ dual X) X (dual X)).hom) (a, b) r =
      if r.1.1 = a ∧ r.1.2 = r.2.1 ∧ r.2.2 = b then 1 else 0 := by
  obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := r
  rw [rightUnitor_inv_eq, associator_inv_eq, associator_hom_eq, mono_whiskerRight,
    mono_whiskerRight, mat_mono_comp, mono_comp_mono, mat_comp_mono]
  simp only [cocycle_eq_one ζ h1, inv_one, Units.val_one, one_mul, mul_one]
  change mat ((X ◁ coevL X) ▷ dual X) (((a, PUnit.unit), b) : (X.ι × PUnit) × X.ι)
    (((x, (y, z)), w) : (X.ι × (X.ι × X.ι)) × X.ι) = _
  rw [mat_whiskerRight, mat_whiskerLeft, mat_coevL]
  by_cases e1 : b = w
  · by_cases e2 : a = x
    · by_cases e3 : y = z
      · rw [if_pos e1, if_pos e2, if_pos e3, if_pos ⟨e2.symm, e3, e1.symm⟩]
      · rw [if_pos e1, if_pos e2, if_neg e3, if_neg fun h => e3 h.2.1]
    · rw [if_pos e1, if_neg e2, if_neg fun h => e2 h.1.symm]
  · rw [if_neg e1, if_neg fun h => e1 h.2.2.symm]

/-- The shift of the group law of `G` by `s`, as morphisms of the coend. -/
noncomputable def shiftMul (s : G) :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
        coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  smap (fun p : G × G => p.1 * p.2 * s⁻¹) (fun _ => 1) (fun _ _ => (mul_one (1 : G)).symm)

/-- The unit `e_s` of the shift by `s`. -/
noncomputable def shiftOne (s : G) :
    𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  smap (fun _ : PUnit => s) (fun _ => 1) (fun _ _ => rfl)

/-- The coproduct `e_g ↦ e_g ⊗ e_g`. -/
noncomputable def diagComul :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
        coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  smap (fun g : G => (g, g)) (fun _ => 1) (fun _ _ => mul_one (1 : G))

/-- The counit `e_g ↦ 1`. -/
noncomputable def sumCounit :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  smap (fun _ : G => PUnit.unit) (fun _ => 1) (fun _ _ => rfl)

/-- The antipode of the shift by `s`. -/
noncomputable def shiftInv (s : G) :
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ) :=
  smap (fun g : G => g⁻¹ * s * s) (fun _ => 1) (fun _ _ => rfl)

variable (h1 : ∀ a b c, ζ.1.1 a b c = 1)

include h1 in
theorem mon_laws (s : G) :
    shiftOne ζ s ▷ _ ≫ shiftMul ζ s = (λ_ (coendObj k (mulAbelianCocycles₃.toCocycle ζ))).hom ∧
    _ ◁ shiftOne ζ s ≫ shiftMul ζ s = (ρ_ (coendObj k (mulAbelianCocycles₃.toCocycle ζ))).hom ∧
    shiftMul ζ s ▷ _ ≫ shiftMul ζ s = (α_ _ _ _).hom ≫ _ ◁ shiftMul ζ s ≫ shiftMul ζ s := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [shiftOne, shiftMul, smap_whiskerRight, whiskerLeft_smap, leftUnitor_hom_eq,
      rightUnitor_hom_eq, associator_hom_eq, mono_eq_smap, smap_comp]
  · refine smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) ?_
    rintro ⟨u, g⟩ _
    change s * g * s⁻¹ = g
    rw [mul_comm s g, mul_inv_cancel_right]
  · refine smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) ?_
    rintro ⟨g, u⟩ _
    change g * s * s⁻¹ = g
    rw [mul_inv_cancel_right]
  · refine smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) ?_
    rintro ⟨⟨a, b⟩, c⟩ _
    change a * b * s⁻¹ * c * s⁻¹ = a * (b * c * s⁻¹) * s⁻¹
    simp only [mul_assoc, mul_comm, mul_left_comm]

include h1 in
theorem comon_laws :
    diagComul ζ ≫ sumCounit ζ ▷ _ = (λ_ (coendObj k (mulAbelianCocycles₃.toCocycle ζ))).inv ∧
    diagComul ζ ≫ _ ◁ sumCounit ζ = (ρ_ (coendObj k (mulAbelianCocycles₃.toCocycle ζ))).inv ∧
    diagComul ζ ≫ _ ◁ diagComul ζ = diagComul ζ ≫ diagComul ζ ▷ _ ≫ (α_ _ _ _).hom := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [diagComul, sumCounit, smap_whiskerRight, whiskerLeft_smap, leftUnitor_inv_eq,
      rightUnitor_inv_eq, associator_hom_eq, mono_eq_smap, smap_comp] <;>
    exact smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) (fun _ _ => rfl)

include h1 in
theorem tensorμ_coendObj :
    tensorμ (coendObj k (mulAbelianCocycles₃.toCocycle ζ))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (coendObj k (mulAbelianCocycles₃.toCocycle ζ))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) =
    smap (fun p : (G × G) × (G × G) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun _ => 1)
      (fun _ _ => rfl) := by
  simp only [tensorμ, associator_hom_eq, associator_inv_eq, braiding_hom_eq, mono_eq_smap,
    smap_whiskerRight, whiskerLeft_smap, smap_comp]
  refine smap_congr (fun p => ?_) (fun _ _ => rfl)
  simp [cocycle_eq_one ζ h1, braid_one_right_eq_one ζ h1]

/-- The Hopf algebra of the group law `(g, h) ↦ g h s⁻¹` on the coend. -/
@[instance_reducible]
noncomputable def coendHopfObj (s : G) : HopfObj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) where
  one := shiftOne ζ s
  mul := shiftMul ζ s
  one_mul := (mon_laws ζ h1 s).1
  mul_one := (mon_laws ζ h1 s).2.1
  mul_assoc := (mon_laws ζ h1 s).2.2
  counit := sumCounit ζ
  comul := diagComul ζ
  counit_comul := (comon_laws ζ h1).1
  comul_counit := (comon_laws ζ h1).2.1
  comul_assoc := (comon_laws ζ h1).2.2
  antipode := shiftInv ζ s
  mul_comul := by
    change shiftMul ζ s ≫ diagComul ζ =
      (diagComul ζ ⊗ₘ diagComul ζ) ≫ _ ≫ (shiftMul ζ s ⊗ₘ shiftMul ζ s)
    rw [tensorμ_coendObj ζ h1]
    simp only [diagComul, shiftMul, smap_tensorHom, smap_comp]
    exact smap_congr (fun _ => by simp) (fun _ _ => rfl)
  one_comul := by
    change shiftOne ζ s ≫ diagComul ζ = (λ_ (𝟙_ _)).inv ≫ (shiftOne ζ s ⊗ₘ shiftOne ζ s)
    simp only [diagComul, shiftOne, leftUnitor_inv_eq, mono_eq_smap, smap_tensorHom, smap_comp]
    exact smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) (fun _ _ => rfl)
  mul_counit := by
    change shiftMul ζ s ≫ sumCounit ζ = (sumCounit ζ ⊗ₘ sumCounit ζ) ≫ (λ_ (𝟙_ _)).hom
    simp only [shiftMul, sumCounit, leftUnitor_hom_eq, mono_eq_smap, smap_tensorHom, smap_comp]
    exact smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) (fun _ _ => rfl)
  one_counit := by
    change shiftOne ζ s ≫ sumCounit ζ = 𝟙 _
    simp only [shiftOne, sumCounit, smap_comp, id_eq_smap]
    exact smap_congr (fun _ => by simp) (fun _ _ => rfl)
  antipode_left := by
    change diagComul ζ ≫ shiftInv ζ s ▷ _ ≫ shiftMul ζ s = sumCounit ζ ≫ shiftOne ζ s
    simp only [diagComul, shiftInv, shiftMul, sumCounit, shiftOne, smap_whiskerRight, smap_comp]
    refine smap_congr (fun _ => by simp) (fun g _ => ?_)
    change g⁻¹ * s * s * g * s⁻¹ = s
    rw [mul_comm (g⁻¹ * s * s) g]
    simp [mul_assoc]
  antipode_right := by
    change diagComul ζ ≫ _ ◁ shiftInv ζ s ≫ shiftMul ζ s = sumCounit ζ ≫ shiftOne ζ s
    simp only [diagComul, shiftInv, shiftMul, sumCounit, shiftOne, whiskerLeft_smap, smap_comp]
    refine smap_congr (fun _ => by simp) (fun g _ => ?_)
    change g * (g⁻¹ * s * s) * s⁻¹ = s
    simp [mul_assoc]

include h1 in
/-- The product of the group algebra on the components. -/
theorem tensorHom_coendι_comp_shiftMul (L M : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (coendι L ⊗ₘ coendι M) ≫ shiftMul ζ 1 =
      Functor.LaxMonoidal.μ (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) _ _ ≫
        (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))).map (dualCoendBraidLM L M) ≫
          coendι (L ⊗ M) := by
  classical
  rw [Functor.LaxMonoidal.id_μ, Category.id_comp, Functor.id_map, dualCoendBraidLM,
    leftDualTensorIso_inv_eq ζ h1]
  simp only [coendι_eq_smap, shiftMul, associator_hom_eq, associator_inv_eq, braiding_hom_eq,
    mono_eq_smap, whiskerLeft_smap, smap_tensorHom, smap_comp]
  refine smap_congr (fun p => ?_) ?_
  · obtain ⟨⟨l, l'⟩, ⟨m, m'⟩⟩ := p
    by_cases e1 : l = l' <;> by_cases e2 : m = m' <;>
      simp [cocycle_eq_one ζ h1, tensor_deg, e1, e2,
        Equiv.prodAssoc, Equiv.prodComm, leftDual_eq]
    · change (1 : k) = (ζ.1.2 _ (M.deg m' * (M.deg m')⁻¹) : kˣ)
      rw [mul_inv_cancel, braid_one_right_eq_one ζ h1, Units.val_one]
    · exact fun h => absurd (congrArg Prod.snd h) e2
    · exact fun h => absurd (congrArg Prod.fst h) e1
    · exact ((congrArg _ (if_neg fun h => e1 (congrArg Prod.fst h))).trans (mul_zero _)).symm
  · rintro ⟨⟨l, l'⟩, ⟨m, m'⟩⟩ _
    change L.deg l * M.deg m * 1⁻¹ = L.deg l * M.deg m
    rw [inv_one, mul_one]

include h1 in
/-- The counit of the group algebra on the components is the evaluation. -/
theorem coendι_comp_sumCounit (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendι X ≫ sumCounit ζ =
      (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))).map (evL X) ≫
        Functor.OplaxMonoidal.η (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  classical
  rw [Functor.OplaxMonoidal.id_η, Category.comp_id, Functor.id_map]
  apply hom_ext
  rintro ⟨a, b⟩ u
  obtain ⟨⟩ := u
  rw [coendι_eq_smap, sumCounit, smap_comp, mat_smap]
  refine Eq.trans ?_ (mat_evL_of_trivial ζ h1 X a b PUnit.unit).symm
  by_cases e : a = b <;> simp [e]

include h1 in
/-- The coproduct of the group algebra on the components. -/
theorem coendι_comp_diagComul (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    coendι X ≫ diagComul ζ =
      (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))).map
        ((ρ_ X).inv ▷ dual X ≫ (X ◁ coevL X) ▷ dual X ≫ (α_ X (dual X) X).inv ▷ dual X ≫
          (α_ (X ⊗ dual X) X (dual X)).hom) ≫
        Functor.OplaxMonoidal.δ (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) _ _ ≫
          (coendι X ⊗ₘ coendι X) := by
  classical
  rw [Functor.OplaxMonoidal.id_δ, Category.id_comp, Functor.id_map]
  apply hom_ext
  rintro ⟨a, b⟩ q
  have hr : (coendι X ⊗ₘ coendι X) = smap (X := (X ⊗ dual X) ⊗ (X ⊗ dual X))
      (Y := coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
        coendObj k (mulAbelianCocycles₃.toCocycle ζ))
      (fun p : (X.ι × X.ι) × (X.ι × X.ι) => (X.deg p.1.1, X.deg p.2.1))
      (fun p : (X.ι × X.ι) × (X.ι × X.ι) =>
        (if p.1.1 = p.1.2 then 1 else 0) * if p.2.1 = p.2.2 then 1 else 0)
      (fun p hp => tensorHom_deg_aux ζ p hp) := by
    rw [coendι_eq_smap, smap_tensorHom]
    exact smap_congr (fun _ => rfl) (fun _ _ => rfl)
  have hl : coendι X ≫ diagComul ζ = smap (X := X ⊗ dual X)
      (Y := coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗
        coendObj k (mulAbelianCocycles₃.toCocycle ζ))
      (fun p : X.ι × X.ι => (X.deg p.1, X.deg p.1))
      (fun p : X.ι × X.ι => (if p.1 = p.2 then 1 else 0) * 1)
      (fun p hp => comul_deg_aux ζ p hp) := by
    rw [coendι_eq_smap, diagComul, smap_comp]
    exact smap_congr (fun _ => rfl) (fun _ _ => rfl)
  rw [hr, hl, mat_smap]
  refine Eq.trans ?_ (mat_comp_apply _ _ _ _).symm
  change _ = ∑ r : (X.ι × X.ι) × (X.ι × X.ι), _
  refine Eq.trans ?_ (Finset.sum_eq_single (((a, a), (a, b)) : (X.ι × X.ι) × (X.ι × X.ι)) ?_ ?_).symm
  · rw [mat_coendComulLeg ζ h1, if_pos (show a = a ∧ a = a ∧ b = b from ⟨rfl, rfl, rfl⟩), mat_smap]
    by_cases e : a = b <;> simp [e]
  · rintro ⟨⟨x, y⟩, ⟨z, w⟩⟩ _ hne
    rw [mat_coendComulLeg ζ h1, mat_smap]
    by_cases e1 : x = a ∧ y = z ∧ w = b
    · obtain ⟨rfl, rfl, rfl⟩ := e1
      have e4 : ¬ x = y := fun e => hne (by rw [e])
      simp [e4]
    · rw [if_neg e1, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- The product of the shift by `s` determines `s`. -/
theorem eq_of_shiftMul_eq [Nontrivial k] {s t : G}
    (h : shiftMul (k := k) ζ s = shiftMul ζ t) : s = t := by
  by_contra hst
  have e := congrArg (fun φ => mat φ ((1, 1) : G × G) t⁻¹) h
  simp only [shiftMul, mat_smap, one_mul, inv_inj, if_neg hst] at e
  exact zero_ne_one e

/-- A product has only one unit. -/
theorem one_eq_shiftOne {η' : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ)}
    (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (hη : η' ▷ _ ≫ shiftMul ζ 1 = (λ_ (coendObj k (mulAbelianCocycles₃.toCocycle ζ))).hom) :
    η' = shiftOne ζ 1 := by
  have e₁ : (η' ⊗ₘ shiftOne ζ 1) ≫ shiftMul ζ 1 = (ρ_ (𝟙_ _)).hom ≫ η' := by
    rw [tensorHom_def, Category.assoc, (mon_laws ζ h1 1).2.1, rightUnitor_naturality]
  have e₂ : (η' ⊗ₘ shiftOne ζ 1) ≫ shiftMul ζ 1 = (λ_ (𝟙_ _)).hom ≫ shiftOne ζ 1 := by
    rw [tensorHom_def', Category.assoc, hη, leftUnitor_naturality]
  rw [← unitors_equal] at e₁
  exact (cancel_epi (λ_ (𝟙_ _)).hom).1 (e₁.symm.trans e₂)

omit [Fintype G] [DecidableEq G] in
theorem unit_unitor_laws :
    ((λ_ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom =
      (ρ_ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom) :=
  MonoidalCategory.unitors_equal

include h1 in
omit [Fintype G] [DecidableEq G] in
theorem tensorμ_unit :
    tensorμ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (𝟙_ _) (𝟙_ _) (𝟙_ _) = 𝟙 _ := by
  classical
  simp only [tensorμ, associator_hom_eq, associator_inv_eq, braiding_hom_eq, mono_eq_smap,
    smap_whiskerRight, whiskerLeft_smap, smap_comp, id_eq_smap]
  refine smap_congr (fun p => ?_) (fun _ _ => rfl)
  simp [cocycle_eq_one ζ h1, braid_one_right_eq_one ζ h1, unit_deg]

/-- The unit object as a Hopf algebra, for a trivial associator. -/
@[instance_reducible]
noncomputable def unitHopfObj : HopfObj (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) where
  one := 𝟙 _
  mul := (λ_ _).hom
  counit := 𝟙 _
  comul := (λ_ _).inv
  antipode := 𝟙 _
  one_mul := by simp
  mul_one := by simp [unit_unitor_laws]
  mul_assoc := by monoidal
  counit_comul := by simp
  comul_counit := by monoidal
  comul_assoc := by monoidal
  mul_comul := by
    change (λ_ _).hom ≫ (λ_ _).inv = ((λ_ _).inv ⊗ₘ (λ_ _).inv) ≫ _ ≫ ((λ_ _).hom ⊗ₘ (λ_ _).hom)
    rw [tensorμ_unit ζ h1]
    monoidal
  one_comul := by
    change 𝟙 _ ≫ (λ_ _).inv = (λ_ (𝟙_ _)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  mul_counit := by
    change (λ_ _).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ _)).hom
    simp
  one_counit := Category.id_comp _
  antipode_left := by monoidal
  antipode_right := by monoidal

end Coend

end VecG

end TensorCat
