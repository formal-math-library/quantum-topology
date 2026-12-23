import Canon.Lemmas.MainEquivalence.HighestParts.CentralDegrees
import Canon.Lemmas.MainEquivalence.HighestParts.CentralQuotients
import Canon.Lemmas.MainEquivalence.HighestParts.ExtendedAutomorphisms
import Canon.Lemmas.MainEquivalence.HighestParts.LineShifts
import Canon.Lemmas.MainEquivalence.HighestParts.QuotientCentre
import Canon.Lemmas.MainEquivalence.HighestParts.RestrictedProducts
import Canon.Lemmas.MainEquivalence.HighestParts.ShiftedAutomorphisms
import Canon.Lemmas.MainEquivalence.HighestParts.ShiftedProducts

/-!
# Products of representations that depend on a degree under the centre

Let products of the representations of a monoid depend on a degree in the group of the characters of
the centre of its group of units. After automorphisms that depend on the degree they are the
ordinary products up to scalars, if one factor is irreducible and the other is a product of
irreducible representations.

On the representations whose degrees are multiples of the degree `l` of the character that cuts out
the group, no scalars are left: these are the representations of a quotient of the group, whose
degrees are integers, and the character moves the products for one degree to those for the next.

## Main results

* `MainEquivalence.ShiftedProducts.exists_degreeAutomorphisms`: degrees that are multiples of `l`.
* `MainEquivalence.ShiftedProducts.exists_products_of_isCentreInclusion`: all degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra Functor.LaxMonoidal FDComod
open LanglandsStatement (IsCentreInclusion)

namespace MainEquivalence

/-- Classes modulo the multiples of an element of infinite order. -/
theorem exists_section_zmultiples {Γ : Type*} [AddCommGroup Γ] {l : Γ}
    (hl : ∀ n : ℤ, n • l = 0 → n = 0) :
    ∃ (s : Γ → Γ) (n : Γ → ℤ), (∀ b, s b + n b • l = b) ∧
      ∀ b (x : ℤ), s (b + x • l) = s b ∧ n (b + x • l) = n b + x := by
  let s (b : Γ) : Γ := (QuotientAddGroup.mk (s := AddSubgroup.zmultiples l) b).out
  have h (b : Γ) : ∃ n : ℤ, s b + n • l = b := by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := QuotientAddGroup.mk_out_eq_add (AddSubgroup.zmultiples l) b
    exact ⟨-n, by simp [s, hn]⟩
  choose n hn using h
  have hs (b : Γ) (x : ℤ) : s (b + x • l) = s b :=
    congrArg Quotient.out (QuotientAddGroup.eq.2 ⟨-x, by simp⟩)
  refine ⟨s, n, hn, fun b x => ⟨hs b x, sub_eq_zero.1 (hl _ ?_)⟩⟩
  have h₁ := hn (b + x • l)
  rw [hs] at h₁
  rw [sub_smul, add_smul, sub_eq_zero]
  exact add_left_cancel (h₁.trans (by rw [← add_assoc, hn b]))

namespace ShiftedProducts

variable {k A H : Type u} {Γ : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
  [Bialgebra k A] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Γ] {i : A →ₐc[k] H} {g : A}
  (hH : IsReductive k H) (hi : Function.Injective i) (hg : IsGroupLikeElem k g)
  (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
  {φ : H →ₐc[k] AddMonoidAlgebra k Γ} (hφ : IsCentreInclusion φ) {l : Γ}
  (hl : ∀ n : ℤ, n • l = 0 → n = 0) (hgl : φ (i g) = AddMonoidAlgebra.single l 1)
  (E : ShiftedProducts fun v (V : FDComod k A) => weightSpace (φ.comp i) V v = ⊤)

include hH hi hg hloc hφ hl hgl

/-- **Products for degrees that are multiples of the degree of the character** are the ordinary ones
after automorphisms that depend on the degree. -/
theorem exists_degreeAutomorphisms :
    ∃ κ : Γ → (𝟭 (FDComod k A) ≅ 𝟭 _), ∀ (b : Γ) (x y : ℤ) (V W : FDComod k A),
      weightSpace (φ.comp i) V (x • l) = ⊤ → weightSpace (φ.comp i) W (y • l) = ⊤ →
        (E.iso b V W).hom ≫ (κ b).hom.app (V ⊗ W) =
          (κ b).hom.app V ⊗ₘ (κ (b + x • l)).hom.app W := by
  -- representations of a quotient
  obtain ⟨A', H', _, _, _, _, i', j, j', g', ζ, hH', _, _, hi', hj, hji, h₀, hp, hg', hζg, hloc',
    hw, hJ⟩ := exists_centralQuotient hH hi hg hloc hφ hl hgl
  have hζ := exists_forall_act_eq_smul_of_quotient hφ hi' hji h₀ hp hg' hloc' hw
  have := SatakeTheory.MainEquivalence.isSemisimple_comod hH hi
  have := SatakeTheory.MainEquivalence.isSemisimple_comod hH' hi'
  let J := corestrict j.toCoalgHom
  have hζ₀ (V : FDComod k A') [Simple V] : ∃ x, weightSpace ζ V x = ⊤ := by
    have : Simple (J.obj V) := LanglandsSatake.simple_corestrictObj_of_injective j.toCoalgHom hj V
    have : Nontrivial V := nontrivial_irreducible V
    obtain ⟨v, hv⟩ := CentralDegree.exists_weightSpace_eq_top hφ hi (J.obj V)
    by_contra! h
    have h₁ (x : ℤ) : weightSpace ζ V x = ⊥ := by
      have h₂ := (iSupIndep_weightSpace (φ.comp i) (J.obj V)).pairwiseDisjoint
        fun e : v = x • l => h x ((hw V x).trans (e ▸ hv))
      rw [hw]
      exact top_disjoint.1 (hv ▸ h₂)
    have h₂ := iSup_weightSpace ζ V
    simp only [h₁, iSup_bot] at h₂
    exact bot_ne_top h₂
  -- automorphisms for the quotient, extended to all representations
  choose E' hE' using E.exists_restriction hj hw
  choose r hr using fun b => (E' b).exists_shift hi' hg' hζg
  choose κ hκ using fun b => (E' b).exists_automorphisms hH' hi' hg' hloc' hζ hζ₀ (hr b)
  choose κ' hκ' using fun b n => exists_extended_automorphism hj (κ b n)
  obtain ⟨s, n, hs, hsn⟩ := exists_section_zmultiples hl
  refine ⟨fun b => κ' (s b) (n b), fun b x y V W hV hW => ?_⟩
  obtain ⟨V', ⟨e⟩⟩ := hJ V x hV
  obtain ⟨W', ⟨f⟩⟩ := hJ W y hW
  have h₁ := hE' (s b) (n b) V' W'
  rw [hs] at h₁
  have h₂ : (κ' (s b) (n b)).hom.app (J.obj V' ⊗ J.obj W') ≫ μ J V' W' =
      μ J V' W' ≫ J.map ((κ (s b) (n b)).hom.app (V' ⊗ W')) :=
    ((κ' (s b) (n b)).hom.naturality (μ J V' W')).symm.trans (congrArg (_ ≫ ·) (hκ' _ _ _))
  have h₃ : (E.iso b (J.obj V') (J.obj W')).hom ≫
      (κ' (s b) (n b)).hom.app (J.obj V' ⊗ J.obj W') =
        (κ' (s b) (n b)).hom.app (J.obj V') ⊗ₘ (κ' (s b) (n b + x)).hom.app (J.obj W') := by
    rw [← cancel_mono (μ J V' W'), Category.assoc, h₂, ← reassoc_of% h₁, ← J.map_comp,
      hκ _ _ x V' W' ((hw V' x).trans (CentralDegree.weightSpace_eq_top_of_iso e.symm hV)), hκ',
      hκ']
    exact (μ_natural J _ _).symm
  change _ ≫ (κ' (s b) (n b)).hom.app (V ⊗ W) =
    (κ' (s b) (n b)).hom.app V ⊗ₘ (κ' (s (b + x • l)) (n (b + x • l))).hom.app W
  rw [(hsn b x).1, (hsn b x).2, ← cancel_epi (e.hom ⊗ₘ f.hom), ← Category.assoc, E.natural,
    Category.assoc]
  have h₄ := (κ' (s b) (n b)).hom.naturality (e.hom ⊗ₘ f.hom)
  have h₅ := (κ' (s b) (n b)).hom.naturality e.hom
  have h₆ := (κ' (s b) (n b + x)).hom.naturality f.hom
  simp only [Functor.id_obj, Functor.id_map] at h₄ h₅ h₆
  rw [h₄, reassoc_of% h₃, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₅, h₆]

/-- **Products that depend on a degree under the centre** are the ordinary ones up to scalars after
automorphisms that depend on the degree. -/
theorem exists_products_of_isCentreInclusion :
    ∃ (a : Γ → (𝟭 (FDComod k A) ≅ 𝟭 _)) (P : ObjectProperty (FDComod k A)),
      (∀ V [Simple V], P V) ∧ (∀ Y W [Simple W], P Y → P (Y ⊗ W)) ∧
      (∀ Y, P Y → ∃ y, weightSpace (φ.comp i) Y y = ⊤ ∧ ∀ b (W : FDComod k A) [Simple W],
        ∃ r : k, r ≠ 0 ∧ (E.iso b Y W).hom ≫ (a b).hom.app (Y ⊗ W) =
          r • ((a b).hom.app Y ⊗ₘ (a (b + y)).hom.app W)) ∧
      ∀ (b w : Γ) {c : Γ} {C : FDComod k A} [Simple C], weightSpace (φ.comp i) C c = ⊤ →
        c ∈ AddSubgroup.zmultiples l → ∃ r : k, r ≠ 0 ∧ ∀ {W}, weightSpace (φ.comp i) W w = ⊤ →
          (E.iso b C W).hom ≫ (a b).hom.app (C ⊗ W) =
            r • ((a b).hom.app C ⊗ₘ (a (b + c)).hom.app W) := by
  have := hH.1
  have : IsDomain H := isDomain_of_connectedSpace k H
  have : IsDomain A := hi.isDomain (i : A →ₐ[k] H).toRingHom
  have := SatakeTheory.MainEquivalence.isSemisimple_comod hH hi
  have := SatakeTheory.MainEquivalence.isSemisimple_comod hH (i := BialgHom.id k H) fun _ _ h => h
  obtain ⟨κ, hκ⟩ := exists_degreeAutomorphisms hH hi hg hloc hφ hl hgl E
  refine E.exists_products (κ := κ) CentralDegree.weightSpace_tensorObj_eq_top (fun S _ => ?_)
    (fun {x X S} _ f hf hX => ?_) (fun {x S} _ hS => ?_) ?_
  · obtain ⟨v, hv⟩ := CentralDegree.exists_weightSpace_eq_top hφ hi S
    exact ⟨v, hv, fun w hw => CentralDegree.weight_eq_of_hom_ne_zero hw hv (id_nonzero S)⟩
  · obtain ⟨v, hv⟩ := CentralDegree.exists_weightSpace_eq_top hφ hi S
    exact CentralDegree.weight_eq_of_hom_ne_zero hv hX hf ▸ hv
  · obtain ⟨Z, hZ, z, hz, n, hn⟩ := CentralDegree.exists_simple_add_eq_nsmul hφ hi hg hloc hgl hS
    exact ⟨z, Z, hZ, hz, n, hn.symm ▸ natCast_zsmul l n⟩
  · rintro b _ _ V W hV hW ⟨x, rfl⟩ ⟨y, rfl⟩
    exact hκ b x y V W hV hW

end ShiftedProducts

end MainEquivalence
