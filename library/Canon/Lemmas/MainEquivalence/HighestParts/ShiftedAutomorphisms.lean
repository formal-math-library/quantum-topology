import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.MainEquivalence.HighestParts.MonoidalExchange
import Canon.Lemmas.MainEquivalence.HighestParts.WeightProducts
import Canon.MainEquivalence.ShiftedProducts

/-!
# Products that depend on a degree are products

Let the products of the representations of a monoid depend on an integer, so that those for `n` and
`n + 1` agree up to automorphisms of the representations. If the centre of the monoid is small, they
are the ordinary products up to such automorphisms.

## Main results

* `MainEquivalence.exists_automorphism_of_coreMonoidal`: products of restrictions to a group.
* `MainEquivalence.ShiftedProducts.exists_automorphisms`: products that depend on an integer.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra Functor.LaxMonoidal FDComod WithConv

namespace MainEquivalence

variable {k A H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Bialgebra k A]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {i : A →ₐc[k] H} {g : A}

/-- Each family in a group, indexed by the integers, consists of the quotients of neighbours in
another one. -/
theorem exists_forall_succ_eq_mul {G : Type*} [Group G] (r : ℤ → G) :
    ∃ u : ℤ → G, u 0 = 1 ∧ ∀ n, u (n + 1) = r n * u n := by
  refine ⟨Int.rec (fun n => Nat.rec 1 (fun m p => r m * p) n) fun n =>
    Nat.rec (r (-1))⁻¹ (fun m p => (r (Int.negSucc (m + 1)))⁻¹ * p) n, rfl, fun n => ?_⟩
  rcases n with n | n | n
  · rfl
  · exact (mul_inv_cancel _).symm
  · exact (mul_inv_cancel_left _ _).symm

variable {ζ : A →ₐc[k] AddMonoidAlgebra k ℤ} (hH : IsReductive k H) (hi : Function.Injective i)
  (hg : IsGroupLikeElem k g) (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
  (hζ : ∀ p : A →ₐ[k] k, (∀ N : FDComod k A, Function.Bijective (act p.toLinearMap N)) →
    (∀ θ : A →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ)) →
      ∃ f : ℤ → k, ∀ (N : FDComod k A) (n : ℤ), ∀ v ∈ weightSpace ζ N n,
        act p.toLinearMap N v = f n • v)

include hH hi hg hloc hζ

/-- **Products of restrictions are the ordinary ones** up to automorphisms, if the invertible
central points of the monoid act by functions of the weight. -/
theorem exists_automorphism_of_coreMonoidal (c : (corestrict i.toCoalgHom).CoreMonoidal) :
    ∃ κ : 𝟭 (FDComod k A) ≅ 𝟭 _, ∀ (V W : FDComod k A) (a : V ⊗ W ⟶ V ⊗ W),
      (c.μIso V W).hom = μ (corestrict i.toCoalgHom) V W ≫ (corestrict i.toCoalgHom).map a →
        κ.hom.app (V ⊗ W) = (κ.hom.app V ⊗ₘ κ.hom.app W) ≫ a := by
  have := hH.1
  have := HopfAlgebra.isDomain_of_connectedSpace k H
  have := LanglandsSatake.full_corestrict i.toCoalgHom hi
  have := LanglandsSatake.faithful_corestrict i.toCoalgHom
  obtain ⟨T, c', j, hj⟩ : ∃ (T : FDComod k A ⥤ FDComod k H) (c' : T.CoreMonoidal)
      (j : corestrict i.toCoalgHom ≅ T), ∀ V W, (j.hom.app V ⊗ₘ j.hom.app W) ≫
        (c'.μIso V W).hom = (c.μIso V W).hom ≫ j.hom.app (V ⊗ W) := ⟨_, c, .refl _, by simp⟩
  let J : FDComod k A ⥤ FDComod k H := corestrict i.toCoalgHom
  have : J.Additive := ⟨hom_ext rfl⟩
  have : J.Linear k := ⟨fun _ _ => hom_ext rfl⟩
  let _ : T.Monoidal := c'.toMonoidal
  have := Functor.additive_of_iso j
  have := Functor.linear_of_iso k j
  have hT V : Nonempty (T.obj V ≅ J.obj V) := ⟨(j.app V).symm⟩
  obtain ⟨e, he⟩ := SatakeTheory.MainEquivalence.exists_monoidal_iso_corestrict hH hi hg hloc T
    (SatakeTheory.MainEquivalence.map_flip_of_forall_iso hi (fun M =>
      isActSemisimple_of_corestrictObj (i := i.toCoalgHom) hi (hH.isActSemisimple _)) hζ T hT)
    fun V _ => hT V
  let κ : 𝟭 (FDComod k A) ≅ 𝟭 _ := Functor.fullyFaithfulCancelRight J (e ≪≫ j.symm :)
  have hκ V : J.map (κ.hom.app V) ≫ j.hom.app V = e.hom.app V := by
    refine (congrArg (· ≫ _) (J.map_preimage _)).trans ((Category.assoc _ _ _).trans ?_)
    rw [Iso.symm_hom, j.inv_hom_id_app, Category.comp_id]
  refine ⟨κ, fun V W a ha => J.map_injective ?_⟩
  have h₁ : μ J V W ≫ e.hom.app (V ⊗ W) = (e.hom.app V ⊗ₘ e.hom.app W) ≫ μ T V W := he.tensor V W
  have h₂ : (j.hom.app V ⊗ₘ j.hom.app W) ≫ μ T V W = μ J V W ≫ J.map a ≫ j.hom.app (V ⊗ W) :=
    (hj V W).trans ((congrArg (· ≫ _) ha).trans (Category.assoc _ _ _))
  rw [← cancel_epi (μ J V W), ← cancel_mono (j.hom.app (V ⊗ W)), Category.assoc, hκ, h₁, ← hκ, ← hκ,
    ← tensorHom_comp_tensorHom, Category.assoc, h₂, J.map_comp, ← μ_natural_assoc, Category.assoc]
  rfl

/-- **Products that depend on an integer are the ordinary ones** up to automorphisms, if those for
`n` and `n + 1` are the same up to automorphisms and irreducible representations have one weight. -/
theorem ShiftedProducts.exists_automorphisms
    (hζ₀ : ∀ (V : FDComod k A) [Simple V], ∃ x, weightSpace ζ V x = ⊤)
    (E : ShiftedProducts fun (x : ℤ) (V : FDComod k A) => weightSpace ζ V x = ⊤)
    {r : ℤ → (𝟭 (FDComod k A) ≅ 𝟭 _)}
    (hr : ∀ n x V W, weightSpace ζ V x = ⊤ → (E.iso n V W).hom ≫ (r n).hom.app (V ⊗ W) =
      ((r n).hom.app V ⊗ₘ (r (n + x)).hom.app W) ≫ (E.iso (n + 1) V W).hom) :
    ∃ κ : ℤ → (𝟭 (FDComod k A) ≅ 𝟭 _), ∀ n x V W, weightSpace ζ V x = ⊤ →
      (E.iso n V W).hom ≫ (κ n).hom.app (V ⊗ W) =
        (κ n).hom.app V ⊗ₘ (κ (n + x)).hom.app W := by
  have := SatakeTheory.MainEquivalence.isSemisimple_comod hH hi
  have : (corestrict i.toCoalgHom).Additive := ⟨hom_ext rfl⟩
  obtain ⟨u, hu₀, hu⟩ := exists_forall_succ_eq_mul (G := Aut (𝟭 (FDComod k A))) r
  let a (n : ℤ) (V : FDComod k A) : V ≅ V := (u n).app V
  let b (n : ℤ) (V : FDComod k A) : V ≅ V := (r n).app V
  have ha₀ (V) : (a 0 V).hom = 𝟙 V := by
    simp only [a, hu₀]
    rfl
  have ha (n V) : (a (n + 1) V).hom = (a n V).hom ≫ (b n V).hom := by
    simp only [a, hu]
    rfl
  have na (n) {V W : FDComod k A} (f : V ⟶ W) : f ≫ (a n W).hom = (a n V).hom ≫ f :=
    (u n).hom.naturality f
  replace hr (n x V W) (hV : weightSpace ζ V x = ⊤) : (E.iso n V W).hom ≫ (b n (V ⊗ W)).hom =
      ((b n V).hom ⊗ₘ (b (n + x) W).hom) ≫ (E.iso (n + 1) V W).hom := hr n x V W hV
  have hau n V : (u n).hom.app V = (a n V).hom := rfl
  clear_value a b
  let ε (x : ℤ) (V W : FDComod k A) : V ⊗ W ≅ V ⊗ W := E.iso 0 V W ≪≫ whiskerLeftIso V (a x W)
  have hε (n x V W) (hV : weightSpace ζ V x = ⊤) : (ε x V W).hom ≫ (a n (V ⊗ W)).hom =
      ((a n V).hom ⊗ₘ (a (n + x) W).hom) ≫ (E.iso n V W).hom := by
    have step (n : ℤ) : (ε x V W).hom ≫ (a (n + 1) (V ⊗ W)).hom =
          ((a (n + 1) V).hom ⊗ₘ (a (n + 1 + x) W).hom) ≫ (E.iso (n + 1) V W).hom ↔
        (ε x V W).hom ≫ (a n (V ⊗ W)).hom =
          ((a n V).hom ⊗ₘ (a (n + x) W).hom) ≫ (E.iso n V W).hom := by
      rw [add_right_comm n 1 x, ha, ha, ha, ← tensorHom_comp_tensorHom, Category.assoc,
        ← hr n x V W hV, ← Category.assoc, ← Category.assoc, cancel_mono]
    induction n with
    | zero =>
      rw [ha₀, ha₀, zero_add, E.natural, id_tensorHom, Category.comp_id]
      rfl
    | succ n ih => exact (step n).2 ih
    | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
  have natural (x) {V V' W W' : FDComod k A} (f : V ⟶ V') (f' : W ⟶ W') :
      (f ⊗ₘ f') ≫ (ε x V' W').hom = (ε x V W).hom ≫ (f ⊗ₘ f') := by
    change (f ⊗ₘ f') ≫ (E.iso 0 V' W').hom ≫ V' ◁ (a x W').hom =
      ((E.iso 0 V W).hom ≫ V ◁ (a x W).hom) ≫ (f ⊗ₘ f')
    rw [← Category.assoc, E.natural, Category.assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, na, Category.comp_id, Category.id_comp]
  have assoc (x y) (V W Z : FDComod k A) (hV : weightSpace ζ V x = ⊤) (hW : weightSpace ζ W y = ⊤) :
      (ε x V W).hom ▷ Z ≫ (ε (x + y) (V ⊗ W) Z).hom ≫ (α_ V W Z).hom =
        (α_ V W Z).hom ≫ V ◁ (ε y W Z).hom ≫ (ε x V (W ⊗ Z)).hom := by
    have h₁ := E.natural 0 (ε x V W).hom (𝟙 Z)
    have h₂ := E.natural 0 (𝟙 V) (ε y W Z).hom
    have h₃ := E.assoc 0 hV W Z
    have h₄ := E.natural x (a x W).hom (a (x + y) Z).hom
    rw [tensorHom_id] at h₁
    rw [id_tensorHom] at h₂
    change (ε x V W).hom ▷ Z ≫ ((E.iso 0 (V ⊗ W) Z).hom ≫ (V ⊗ W) ◁ (a (x + y) Z).hom) ≫ _ =
      _ ≫ _ ≫ (E.iso 0 V (W ⊗ Z)).hom ≫ V ◁ (a x (W ⊗ Z)).hom
    rw [reassoc_of% h₂, ← whiskerLeft_comp, hε x y W Z hW, h₄, Category.assoc, reassoc_of% h₁]
    change _ ≫ ((E.iso 0 V W).hom ≫ V ◁ (a x W).hom) ▷ Z ≫ _ = _
    rw [comp_whiskerRight_assoc, reassoc_of% h₃, zero_add]
    have h₅ := MonoidalCategory.associator_naturality (𝟙 V) (a x W).hom (a (x + y) Z).hom
    rw [id_tensorHom, id_tensorHom, MonoidalCategory.tensorHom_def, Category.assoc] at h₅
    rw [h₅, Iso.inv_hom_id_assoc, whiskerLeft_comp]
  obtain ⟨c, hc⟩ := exists_coreMonoidal_of_weights ζ hζ₀ ε natural assoc
    (corestrict i.toCoalgHom)
  obtain ⟨κ, hκ⟩ := exists_automorphism_of_coreMonoidal hH hi hg hloc hζ c
  have hu' n V W x (hV : weightSpace ζ V x = ⊤) :
      (((κ ≪≫ u n).app V).hom ⊗ₘ ((κ ≪≫ u (n + x)).app W).hom) ≫ (E.iso n V W).hom =
        ((κ ≪≫ u n).app (V ⊗ W)).hom := by
    change ((κ.hom.app V ≫ (u n).hom.app V) ⊗ₘ (κ.hom.app W ≫ (u (n + x)).hom.app W)) ≫ _ =
      κ.hom.app (V ⊗ W) ≫ (u n).hom.app (V ⊗ W)
    rw [hau, hau, hau, ← tensorHom_comp_tensorHom, Category.assoc, ← hε n x V W hV,
      hκ _ _ _ (hc x V W hV), Category.assoc]
  refine ⟨fun n => (κ ≪≫ u n).symm, fun n x V W hV =>
    (Iso.comp_inv_eq ((κ ≪≫ u n).app (V ⊗ W))).2 ?_⟩
  rw [← hu' n V W x hV]
  refine (Category.id_comp _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  refine Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm
  exact (id_tensorHom_id V W).symm.trans (congrArg₂ (· ⊗ₘ ·) ((κ ≪≫ u n).app V).inv_hom_id.symm
    ((κ ≪≫ u (n + x)).app W).inv_hom_id.symm)

end MainEquivalence

end
