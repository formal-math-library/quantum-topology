import Canon.Lemmas.TensorCat.FilteredPresentation
import Canon.Lemmas.TensorCat.VecG.InvolutionRep
import Canon.Lemmas.TensorCat.VecG.CoendModels
import Canon.Lemmas.TensorCat.VecG.CoendPairing
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.TensorCat.VecG.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.SmallSkeleton
import Canon.TensorCat.NoetherianRibbon
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The coend of graded vector spaces in a cocompletion

Let `Φ` be an additive monoidal functor from `VecG k ω`, `G` a finite abelian group, to a
preadditive monoidal category.  The image of the coend of graded vector spaces is the coend in
the target and the image of its pairing is the pairing.  When `Φ` is fully faithful and its
values separate morphisms, the image of the quotient by the annihilator is such a quotient.

* `TensorCat.VecG.isDualCoend_map`, `TensorCat.VecG.isPairingOfCoend_map`: the coend and the
  pairing.
* `TensorCat.VecG.exists_isPairingAnnihilator_map`: the annihilator and its quotient, and the
  endomorphisms of the annihilator induced by those of the coend.
* `TensorCat.VecG.toricDatum`, `TensorCat.VecG.sVecDatum`: the data of the toric code and of
  super vector spaces.
* `TensorCat.VecG.toricRep`, `TensorCat.VecG.sVecRep`: their functors to complex representations.
* `TensorCat.VecG.unitRep`: the vector spaces as representations of `ℤ/2` with trivial action.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section Transfer

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {D : Type*} [Category D] [Preadditive D]

/-- The coordinate of the basis vector `a`. -/
def basisCoord {ω : mulCocycles₃ G kˣ} (L : VecG k ω) (a : L.ι) : L ⟶ single k ω (L.deg a) :=
  ofMat (Matrix.of fun (a' : L.ι) (_ : PUnit) => if a' = a then 1 else 0) (fun a' u h => by
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

/-- The coordinate `e_g` of the coend, with values in `δ_g ⊗ δ_g∨`. -/
def coendCoord (ω : mulCocycles₃ G kˣ) (g : G) :
    coendObj k ω ⟶ single k ω g ⊗ (ᘁ(single k ω g) : VecG k ω) :=
  ofMat (X := coendObj k ω) (Y := single k ω g ⊗ dual (single k ω g))
    (Matrix.of fun (x : G) (_ : PUnit × PUnit) => if x = g then 1 else 0) (fun x u h => by
      exfalso
      apply h
      change (1 : G) = g * g⁻¹
      rw [mul_inv_cancel])

omit [Fintype G] [DecidableEq G] in
theorem sum_basisCoord_comp_basisIncl {ω : mulCocycles₃ G kˣ} (L : VecG k ω) :
    ∑ a, basisCoord L a ≫ basisIncl L a = 𝟙 L := by
  apply hom_ext
  intro i j
  rw [mat_sum_apply]
  have h : ∀ a, mat (basisCoord L a ≫ basisIncl L a) i j =
      (if i = a then 1 else 0) * if j = a then 1 else 0 := fun a => by
    rw [mat_comp_apply]
    change ∑ _u : PUnit, _ = _
    rw [Fintype.sum_unique]
    rfl
  simp [h]

theorem sum_coendCoord_comp_coendι (ω : mulCocycles₃ G kˣ) :
    ∑ g, coendCoord ω g ≫ coendι (single k ω g) = 𝟙 (coendObj k ω) := by
  apply hom_ext
  intro x y
  rw [mat_sum_apply]
  have h : ∀ g, mat (coendCoord ω g ≫ coendι (single k ω g)) x y =
      (if x = g then (1 : k) else 0) * if g = y then 1 else 0 := fun g => by
    rw [mat_comp_apply]
    change ∑ p : PUnit × PUnit, _ = _
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    change (if x = g then (1 : k) else 0) *
      (if PUnit.unit = PUnit.unit ∧ g = y then 1 else 0) = _
    simp
  simp [h]

theorem mat_coendι_comp_coendCoord (ω : mulCocycles₃ G kˣ) (g g' : G)
    (p q : PUnit × PUnit) :
    mat (coendι (single k ω g) ≫ coendCoord ω g') p q = if g = g' then 1 else 0 := by
  rw [mat_comp_apply]
  change ∑ x : G, (if p.1 = p.2 ∧ g = x then (1 : k) else 0) * (if x = g' then 1 else 0) = _
  simp [Subsingleton.elim p.1 p.2]

/-- An additive functor carries the coend of graded vector spaces to the coend. -/
theorem isDualCoend_map {ω : mulCocycles₃ G kˣ} (Φ : VecG k ω ⥤ D) [Φ.Additive] :
    IsDualCoend Φ (Φ.obj (coendObj k ω)) fun L => Φ.map (coendι L) := by
  have hι := (isDualCoend_coendObj (k := k) (ω := ω)).1
  refine ⟨fun A B f => by
    rw [← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (hι f), fun Z t ht => ?_⟩
  refine ⟨∑ g, Φ.map (coendCoord ω g) ≫ t (single k ω g), fun L => ?_, fun h hh => ?_⟩
  · have hs : ∀ g, Φ.map (coendι (single k ω g)) ≫
        ∑ g', Φ.map (coendCoord ω g') ≫ t (single k ω g') = t (single k ω g) := fun g => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single g]
      · have h1 : coendι (single k ω g) ≫ coendCoord ω g = 𝟙 _ := hom_ext fun p q => by
          refine (mat_coendι_comp_coendCoord ω g g p q).trans ?_
          rw [if_pos rfl, mat_id_apply, if_pos]
          exact Subsingleton.elim (α := PUnit × PUnit) p q
        rw [← Φ.map_comp_assoc, h1, CategoryTheory.Functor.map_id, Category.id_comp]
      · intro g' _ hg'
        have h0 : coendι (single k ω g) ≫ coendCoord ω g' = 0 := hom_ext fun p q => by
          refine (mat_coendι_comp_coendCoord ω g g' p q).trans ?_
          rw [if_neg (Ne.symm hg'), mat_zero_apply]
        rw [← Φ.map_comp_assoc, h0, Φ.map_zero, zero_comp]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hsplit : ∑ a, Φ.map (basisCoord L a ▷ (ᘁL : VecG k ω)) ≫
        Φ.map (basisIncl L a ▷ (ᘁL : VecG k ω)) = 𝟙 _ := by
      simp only [← Φ.map_comp, ← comp_whiskerRight, ← Φ.map_sum, ← sum_whiskerRight,
        sum_basisCoord_comp_basisIncl, id_whiskerRight, CategoryTheory.Functor.map_id]
    rw [← Category.id_comp (Φ.map (coendι L) ≫ _), ← Category.id_comp (t L), ← hsplit,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Category.assoc, Category.assoc, ht (basisIncl L a)]
    congr 1
    rw [← Φ.map_comp_assoc, show basisIncl L a ▷ (ᘁL : VecG k ω) ≫ coendι L =
        single k ω (L.deg a) ◁ (ᘁ(basisIncl L a)) ≫ coendι (single k ω (L.deg a))
      from hι (basisIncl L a), Φ.map_comp, Category.assoc, hs]
  · rw [← Category.id_comp h, ← Φ.map_id, ← sum_coendCoord_comp_coendι, Φ.map_sum,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun g _ => by rw [Φ.map_comp, Category.assoc, hh]

variable {ζ : mulAbelianCocycles₃ G kˣ} [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]

/-- The image of the pairing of the coend. -/
noncomputable abbrev imagePairing :
    Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
      Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶ 𝟙_ D :=
  Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendPairing ζ) ≫ Functor.OplaxMonoidal.η Φ

/-- An additive monoidal functor carries the pairing of the coend to the pairing. -/
theorem isPairingOfCoend_map :
    IsPairingOfCoend Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (imagePairing Φ) := by
  refine ⟨isDualCoend_map Φ, fun X Y => ?_⟩
  have h := (isPairingOfCoend_coendPairing ζ).2 X Y
  rw [Functor.LaxMonoidal.id_μ, Functor.OplaxMonoidal.id_η, Category.id_comp, Category.comp_id,
    Functor.id_map] at h
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← Φ.map_comp_assoc, h]

/-- The image of a quotient of the coend by the annihilator of the pairing, under a fully
faithful additive monoidal functor whose values separate morphisms, is such a quotient, and
the image of an endomorphism of the coend that descends to the quotient preserves the
annihilator. -/
theorem exists_isPairingAnnihilator_map [Φ.Full] [Φ.Faithful]
    (hext : ∀ ⦃M N : D⦄ (a b : M ⟶ N),
      (∀ (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (p : Φ.obj X ⟶ M), p ≫ a = p ≫ b) → a = b)
    {f : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {π : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ f}
    (hπ : IsPairingCokernel (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ) π)
    (hq : ∀ {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
      (q : X ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ)),
      q ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ = 0 → q ≫ π = 0) :
    ∃ (K : D) (incl : K ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))),
      IsPairingAnnihilator (imagePairing Φ) incl ∧
      (∃ w : incl ≫ Φ.map π = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (Φ.map π) w))) ∧
      ∀ (N : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
        coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (T : f ⟶ f), N ≫ π = π ≫ T →
          ∃ T' : K ⟶ K, incl ≫ Φ.map N = T' ≫ incl := by
  obtain ⟨-, K, incl, ⟨_, hkill, -⟩, w, ⟨hc⟩⟩ := hπ
  obtain ⟨g, hg⟩ := exists_comp_comp_eq_self incl
  have hig : incl ≫ g = 𝟙 K := by
    rw [← cancel_mono incl, Category.assoc, hg, Category.id_comp]
  obtain ⟨s, hs⟩ := CokernelCofork.IsColimit.desc' hc (𝟙 _ - g ≫ incl)
    (by rw [Preadditive.comp_sub, Category.comp_id, hg, sub_self])
  have hs' : π ≫ s = 𝟙 _ - g ≫ incl := hs
  have hsπ : s ≫ π = 𝟙 f := Cofork.IsColimit.hom_ext hc (by
    change π ≫ s ≫ π = π ≫ 𝟙 f
    rw [reassoc_of% hs', Preadditive.sub_comp, Category.id_comp, Category.assoc, w, comp_zero,
      sub_zero, Category.comp_id])
  have hdec : π ≫ s + g ≫ incl = 𝟙 _ := by rw [hs', sub_add_cancel]
  refine ⟨Φ.obj K, Φ.map incl, ⟨?_, ?_, ?_⟩,
    ⟨by rw [← Φ.map_comp, w, Φ.map_zero], ⟨CokernelCofork.IsColimit.ofπ _ _
      (fun h _ => Φ.map s ≫ h) (fun h hh => ?_) (fun h hh m hm => ?_)⟩⟩,
    fun N T hT => ⟨Φ.map (incl ≫ N ≫ g), ?_⟩⟩
  · exact ⟨fun a b hab => by
      have := congrArg (fun x => x ≫ Φ.map g) hab
      simpa [← Φ.map_comp, hig] using this⟩
  · rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Φ.map_comp_assoc, hkill, Φ.map_zero,
      zero_comp, comp_zero]
  · intro K' j _ hj
    have hjπ : j ≫ Φ.map π = 0 := hext _ _ fun X p => by
      obtain ⟨q, hpq⟩ := Φ.map_surjective (p ≫ j)
      have h0 : Φ.map (q ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ) = 0 := by
        have h1 : Φ.map q ▷ _ ≫ Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendPairing ζ) ≫
            Functor.OplaxMonoidal.η Φ = 0 := by
          rw [hpq, comp_whiskerRight, Category.assoc, hj, comp_zero]
        rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Φ.map_comp_assoc] at h1
        exact (cancel_mono (Functor.OplaxMonoidal.η Φ)).1
          (((cancel_epi (Functor.LaxMonoidal.μ Φ _ _)).1
            (h1.trans comp_zero.symm)).trans zero_comp.symm)
      have hq0 := hq q (Φ.map_injective (by rw [h0, Φ.map_zero]))
      rw [← Category.assoc, ← hpq, ← Φ.map_comp, hq0, Φ.map_zero, comp_zero]
    refine ⟨j ≫ Φ.map g, ?_⟩
    conv_rhs => rw [← Category.comp_id j, ← Φ.map_id, ← hdec, Φ.map_add, Φ.map_comp, Φ.map_comp,
      Preadditive.comp_add, reassoc_of% hjπ, zero_comp, zero_add]
    rw [Category.assoc]
  · rw [← Φ.map_comp_assoc, hs', Φ.map_sub, Φ.map_id, Φ.map_comp, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, hh, comp_zero, sub_zero]
  · rw [← hm, ← Φ.map_comp_assoc, hsπ, Φ.map_id, Category.id_comp]
  · rw [← Φ.map_comp, ← Φ.map_comp]
    congr 1
    conv_lhs => rw [← Category.comp_id N, ← hdec, Preadditive.comp_add, Preadditive.comp_add,
      reassoc_of% hT, reassoc_of% w, zero_comp, zero_add]
    simp only [Category.assoc]

omit [MonoidalCategory D] [Φ.Additive] [Φ.Monoidal] in
/-- When all the values of the pairing are `1`, the sum of the coordinates kills what the
pairing kills. -/
theorem comp_coendSum_eq_zero (hβ : ∀ g h, pairingScalar ζ g h = 1)
    {X : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    (q : X ⟶ coendObj k (mulAbelianCocycles₃.toCocycle ζ))
    (hq : q ▷ coendObj k (mulAbelianCocycles₃.toCocycle ζ) ≫ coendPairing ζ = 0) :
    q ≫ coendSum k ζ = 0 := by
  apply hom_ext
  intro a u
  have h := mat_whiskerRight_comp_coendPairing ζ q a 1 u
  rw [hq] at h
  rw [mat_comp_apply]
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun g _ => by rw [hβ, mat_coendSum, Units.val_one]

end Transfer

/-- The complex vector spaces graded by a finite abelian group with a ribbon structure are a
noetherian abelian ribbon category. -/
theorem isNoetherianAbelianRibbon_of_isRibbon {G : Type} [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G ℂˣ)
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) ≅ 𝟭 _) (hθ : IsRibbon θ) :
    IsNoetherianAbelianRibbon ℂ θ := by
  have hT : IsTensor ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) := isTensor
  exact ⟨hθ, hT.abelian, ⟨inferInstance, inferInstance⟩, unit_end,
    fun a => (IsAlgClosed.exists_eq_mul_self a).imp fun _ h => h, finite_hom,
    isNoetherianObject _, small_skeleton _⟩

private theorem two_mul_two_ne_zero {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : (4 : k) ≠ 0 := by
  have : (4 : k) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

/-- Every representation is a filtered colimit of the images of the graded vector spaces of
finite dimension. -/
theorem exists_isColimit_involutionRep {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G]
    {ω : mulCocycles₃ G kˣ} (S : InvolutionDatum k G) (M : Rep.{0} k G) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ VecG k ω)
      (c : Cocone (F ⋙ involutionRep S)), c.pt = M ∧ Nonempty (IsColimit c) := by
  obtain ⟨_, -⟩ := (isTensor (k := k) (ω := ω)).abelian
  have := small_skeleton.{0} ω
  have := preservesFiniteColimits_involutionRep S (ω := ω)
  exact exists_isColimit_of_separating (involutionRep S) (isFinitelyPresentable_involutionRep S)
    (fun _ _ a b h => hom_ext_involutionRep S a b h) M

section Data

variable (k : Type) [Field k] (h2 : (2 : k) ≠ 0)

/-- The bicharacter `(-1)^(g₁ a₁ + g₂ a₂)` of `ℤ/2 × ℤ/2` with the involutions `(1, 0)` and
`(0, 1)`: the data of the toric code. -/
noncomputable def toricDatum : InvolutionDatum k (Multiplicative (ZMod 2 × ZMod 2)) where
  χ := MonoidHom.mk' (fun g => MonoidHom.mk'
      (fun a => zsign k (g.toAdd.1 * a.toAdd.1 + g.toAdd.2 * a.toAdd.2))
      (fun a b => by
        rw [← zsign_add]
        congr 1
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        ring))
    (fun g h => MonoidHom.ext fun a => by
      change zsign k _ = zsign k _ * zsign k _
      rw [← zsign_add]
      congr 1
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
      ring)
  z := Multiplicative.ofAdd (1, 0)
  x := Multiplicative.ofAdd (0, 1)
  z_mul_self := by decide
  x_mul_self := by decide
  sum_eq_zero := by
    refine fun g hg => ?_
    change ∑ a : Multiplicative (ZMod 2 × ZMod 2),
      (zsign k (g.toAdd.1 * a.toAdd.1 + g.toAdd.2 * a.toAdd.2) : k) = 0
    rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun a : ZMod 2 × ZMod 2 => ((zsign k (g.toAdd.1 * a.1 + g.toAdd.2 * a.2) : kˣ) : k)) (fun _ => rfl),
      Fintype.sum_prod_type]
    have h : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 →
        g.toAdd = (0, 1) ∨ g.toAdd = (1, 0) ∨ g.toAdd = (1, 1) := by decide
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
    rcases h g hg with h | h | h <;>
      simp [h, zsign_zero, zsign_one, Finset.sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1),
        show (1 : ZMod 2) + 1 = 0 from by decide]
  sum_eq_zero' := by
    refine fun a ha => ?_
    change ∑ g : Multiplicative (ZMod 2 × ZMod 2),
      (zsign k (g.toAdd.1 * a.toAdd.1 + g.toAdd.2 * a.toAdd.2) : k) = 0
    rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun g : ZMod 2 × ZMod 2 => ((zsign k (g.1 * a.toAdd.1 + g.2 * a.toAdd.2) : kˣ) : k)) (fun _ => rfl),
      Fintype.sum_prod_type]
    have h : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 →
        g.toAdd = (0, 1) ∨ g.toAdd = (1, 0) ∨ g.toAdd = (1, 1) := by decide
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
    rcases h a ha with h | h | h <;>
      simp [h, zsign_zero, zsign_one, Finset.sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1),
        show (1 : ZMod 2) + 1 = 0 from by decide]
  two_ne_zero := h2
  card_ne_zero := by
    rw [show Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 from rfl]
    exact_mod_cast two_mul_two_ne_zero h2

/-- The bicharacter `(-1)^(g a)` of `ℤ/2` with the involution `1` twice: the data of super
vector spaces. -/
noncomputable def sVecDatum : InvolutionDatum k (Multiplicative (ZMod 2)) where
  χ := MonoidHom.mk' (fun g => MonoidHom.mk' (fun a => zsign k (g.toAdd * a.toAdd))
      (fun a b => by rw [← zsign_add, toAdd_mul, mul_add]))
    (fun g h => MonoidHom.ext fun a => by
      change zsign k _ = zsign k _ * zsign k _
      rw [← zsign_add, toAdd_mul, add_mul])
  z := Multiplicative.ofAdd 1
  x := Multiplicative.ofAdd 1
  z_mul_self := by decide
  x_mul_self := by decide
  sum_eq_zero := by
    refine fun g hg => ?_
    change ∑ a : Multiplicative (ZMod 2), (zsign k (g.toAdd * a.toAdd) : k) = 0
    rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun a : ZMod 2 => ((zsign k (g.toAdd * a) : kˣ) : k)) (fun _ => rfl)]
    have h : ∀ g : Multiplicative (ZMod 2), g ≠ 1 → g.toAdd = 1 := by decide
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide),
      h g hg]
    simp [zsign_zero, zsign_one]
  sum_eq_zero' := by
    refine fun a ha => ?_
    change ∑ g : Multiplicative (ZMod 2), (zsign k (g.toAdd * a.toAdd) : k) = 0
    rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun g : ZMod 2 => ((zsign k (g * a.toAdd) : kˣ) : k)) (fun _ => rfl)]
    have h : ∀ g : Multiplicative (ZMod 2), g ≠ 1 → g.toAdd = 1 := by decide
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide),
      h a ha]
    simp [zsign_zero, zsign_one]
  two_ne_zero := h2
  card_ne_zero := by
    rw [show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl]
    exact_mod_cast h2

/-- The braiding of the toric code is that of its data. -/
theorem toricCocycle_eq_datum (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    ((toricCocycle k).1.2 g h : k) = (2 : k)⁻¹ * (1 + (toricDatum k h2).χ g (toricDatum k h2).z) +
      (2 : k)⁻¹ * (1 - (toricDatum k h2).χ g (toricDatum k h2).z) *
        (toricDatum k h2).χ h (toricDatum k h2).x := by
  rw [toricCocycle_braid]
  change (zsign k (g.toAdd.1 * h.toAdd.2) : k) =
    (2 : k)⁻¹ * (1 + zsign k (g.toAdd.1 * 1 + g.toAdd.2 * 0)) +
      (2 : k)⁻¹ * (1 - zsign k (g.toAdd.1 * 1 + g.toAdd.2 * 0)) *
        zsign k (h.toAdd.1 * 0 + h.toAdd.2 * 1)
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz g.toAdd.1 with h1 | h1 <;> rcases hz h.toAdd.2 with h3 | h3 <;>
    simp [h1, h3, zsign_zero, zsign_one] <;> field_simp <;> norm_num

/-- The braiding of super vector spaces is that of their data. -/
theorem sVecCocycle_eq_datum (g h : Multiplicative (ZMod 2)) :
    ((sVecCocycle k).1.2 g h : k) = (2 : k)⁻¹ * (1 + (sVecDatum k h2).χ g (sVecDatum k h2).z) +
      (2 : k)⁻¹ * (1 - (sVecDatum k h2).χ g (sVecDatum k h2).z) *
        (sVecDatum k h2).χ h (sVecDatum k h2).x := by
  rw [sVecCocycle_braid]
  change (zsign k (g.toAdd * h.toAdd) : k) =
    (2 : k)⁻¹ * (1 + zsign k (g.toAdd * 1)) +
      (2 : k)⁻¹ * (1 - zsign k (g.toAdd * 1)) * zsign k (h.toAdd * 1)
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz g.toAdd with h1 | h1 <;> rcases hz h.toAdd with h3 | h3 <;>
    simp [h1, h3, zsign_zero, zsign_one] <;> field_simp <;> norm_num

end Data

/-- The functor of the toric code to the complex representations of `ℤ/2 × ℤ/2`. -/
noncomputable abbrev toricRep : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) ⥤
    Rep.{0} ℂ (Multiplicative (ZMod 2 × ZMod 2)) :=
  involutionRep (toricDatum ℂ two_ne_zero)

/-- The functor of super vector spaces to the complex representations of `ℤ/2`. -/
noncomputable abbrev sVecRep : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) ⥤
    Rep.{0} ℂ (Multiplicative (ZMod 2)) :=
  involutionRep (sVecDatum ℂ two_ne_zero)

noncomputable instance toricRepMonoidal : toricRep.Monoidal :=
  involutionRepMonoidal _ fun _ _ _ => rfl

noncomputable instance sVecRepMonoidal : sVecRep.Monoidal :=
  involutionRepMonoidal _ fun _ _ _ => rfl

/-- The inclusion of the trivial group in `ℤ/2`, for trivial cocycles. -/
def unitHom : CocycleHom (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))
    (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) where
  toMonoidHom := 1
  map_cocycle _ _ _ := rfl

/-- The complex vector spaces as representations of `ℤ/2` with trivial action. -/
noncomputable abbrev unitRep :
    VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) ⥤
      Rep.{0} ℂ (Multiplicative (ZMod 2)) :=
  pushforward unitHom ⋙ sVecRep

/-- The vector spaces are a full subcategory of the representations. -/
theorem full_unitRep : unitRep.Full :=
  have := pushforward_full unitHom fun _ _ _ => Subsingleton.elim _ _
  inferInstance

/-- The braiding of the representations extends the exchange of vector spaces. -/
theorem exists_braiding_unitRep :
    ∃ _ : BraidedCategory (Rep.{0} ℂ (Multiplicative (ZMod 2))), ∀ X Y,
      Functor.LaxMonoidal.μ unitRep X Y ≫ unitRep.map (β_ X Y).hom =
        (β_ (unitRep.obj X) (unitRep.obj Y)).hom ≫ Functor.LaxMonoidal.μ unitRep Y X := by
  obtain ⟨B, hB⟩ := exists_braiding_involutionRep (sVecDatum ℂ two_ne_zero) (sVecCocycle ℂ)
    (fun _ _ _ => rfl) (sVecCocycle_eq_datum ℂ two_ne_zero)
  refine ⟨B, fun X Y => ?_⟩
  have h : Functor.LaxMonoidal.μ (pushforward unitHom) X Y ≫
      (pushforward unitHom).map (β_ X Y).hom =
        (β_ ((pushforward unitHom).obj X) ((pushforward unitHom).obj Y)).hom ≫
          Functor.LaxMonoidal.μ (pushforward unitHom) Y X := by
    apply hom_ext
    intro (p : X.ι × Y.ι) (q : Y.ι × X.ι)
    change mat ((pushμ unitHom X Y).hom ≫ pushMap _ _ (β_ X Y).hom) p q =
      mat ((β_ ((pushforward unitHom).obj X) ((pushforward unitHom).obj Y)).hom ≫
        (pushμ unitHom Y X).hom) p q
    refine (mat_pushμ_hom_comp unitHom (X := X) (Y := Y)
      ((pushforward unitHom).map (β_ X Y).hom) p q).trans (Eq.trans ?_
      (mat_comp_pushμ_hom unitHom (X := Y) (Y := X)
        (β_ ((pushforward unitHom).obj X) ((pushforward unitHom).obj Y)).hom p q).symm)
    change (if (p.2, p.1) = q then ((1 : ℂˣ) : ℂ) else 0) =
      if (p.2, p.1) = q then ((sVecCocycle ℂ).1.2 1 1 : ℂ) else 0
    rw [sVecCocycle_braid, toAdd_one, mul_zero, zsign_zero]
  simp only [unitRep, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
    Functor.comp_obj]
  rw [← Functor.map_comp, h, Functor.map_comp, reassoc_of% (hB _ _)]

end VecG

end TensorCat
