import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalMaps
import Canon.Lemmas.CategoryTheory.Monoidal.PushNaturality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.IteratedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers

/-!
# Powers of maps of pushforwards that vanish on the values of a functor

Let `D` have the convolution product of the objects over a commutative monoid object, and let `N` be
a functor to `D`.  Suppose that for two objects `c'` and `c` over the same base the arrows from
exterior products to the values of `N` are represented by the values of `N` on endofunctors `R'` and
`R` of its source, and that a map `c' ⟶ c` corresponds to a transformation `R ⟶ R'`.  If an iterate
of this transformation vanishes on the maps from a pushforward, then a tensor power of the map of
the pushforwards of `c'` and `c` vanishes on the maps to the values of `N` with this parameter.

## Main results

* `SatakeTheory.CoarseFunctor.tensorPowMap_whiskerRight_comp_eq_zero`: the abstract statement.
* `CategoryTheory.HasPush.tensorPowMap_pushFunctor_comp_eq_zero`: pushforwards.
-/

universe v v' u u' v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory BraidRep

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  [MonoidalCategory D] {N : C ⥤ D} {R R' : C ⥤ C} {ρ : R ⟶ R'} {K K' : D} {φ : K' ⟶ K}
  {κ : Type*} {𝒞 : κ → Type*} [∀ j, Category* (𝒞 j)] {P : ∀ j, 𝒞 j ⥤ D}

omit [HasZeroMorphisms D] in
variable (φ) in
theorem comp_tensorHom_whiskerRight {Q Q' A B Z : D} {ψ : Q' ⟶ Q} {z : A ⟶ B} {i₁ : A ≅ Q' ⊗ Z}
    {i₂ : B ≅ Q ⊗ Z} (h : i₁.hom ≫ ψ ▷ Z = z ≫ i₂.hom) :
    (whiskerLeftIso K' i₁ ≪≫ (α_ K' Q' Z).symm).hom ≫ (φ ⊗ₘ ψ) ▷ Z =
      (φ ⊗ₘ z) ≫ (whiskerLeftIso K i₂ ≪≫ (α_ K Q Z).symm).hom := by
  simp only [whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← tensorHom_id, ← associator_inv_naturality, tensorHom_id, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, h]

/-- **Powers of a map vanish on the values of a functor** with parameters in the images of functors
`P j`, if one factor after the other is moved to an endofunctor `R` of the source. -/
theorem tensorPowMap_whiskerRight_comp_eq_zero
    (hP : ∀ {j} {a a' : 𝒞 j} (f : a ⟶ a'), ∃ (j' : κ) (b b' : 𝒞 j') (g : b ⟶ b'),
      Nonempty (Arrow.mk ((P j').map g) ≅ Arrow.mk (φ ⊗ₘ (P j).map f)))
    (h : ∀ {j} (a : 𝒞 j) {X : C} (f : K ⊗ (P j).obj a ⟶ N.obj X),
      ∃ g : (P j).obj a ⟶ N.obj (R.obj X), ∀ {a' : 𝒞 j} (z : a' ⟶ a) {X' : C} (σ : X ⟶ X'),
        (P j).map z ≫ g ≫ N.map (R.map σ ≫ ρ.app X') = 0 → (φ ⊗ₘ (P j).map z) ≫ f ≫ N.map σ = 0)
    {j : κ} {a : 𝒞 j} {n : ℕ} {X : C}
    (hg : ∀ g : (P j).obj a ⟶ N.obj (iterateObj R X n), g ≫ N.map (iterateMap ρ X n) = 0)
    (f : tensorPow K n ⊗ (P j).obj a ⟶ N.obj X) : tensorPowMap φ n ▷ (P j).obj a ≫ f = 0 := by
  let Z : D := (P j).obj a
  have hz k : ∃ (i : κ) (b b' : 𝒞 i) (g : b ⟶ b'),
      Nonempty (Arrow.mk ((P i).map g) ≅ Arrow.mk (tensorPowMap φ k ▷ Z)) := by
    induction k with
    | zero =>
      refine ⟨j, a, a, 𝟙 a, ⟨Arrow.isoMk (λ_ Z).symm (λ_ Z).symm ?_⟩⟩
      exact (_ ≫= id_whiskerRight _ Z).trans ((Category.comp_id _).trans
        (((P j).map_id a =≫ _).trans (Category.id_comp _)).symm)
    | succ k ih =>
      obtain ⟨i, b, b', g, ⟨s⟩⟩ := ih
      obtain ⟨i', c, c', g', ⟨s'⟩⟩ := hP g
      exact ⟨i', c, c', g', ⟨s' ≪≫ Arrow.isoMk _ _ (comp_tensorHom_whiskerRight φ
        (i₁ := Arrow.leftFunc.mapIso s) (i₂ := Arrow.rightFunc.mapIso s) s.hom.w)⟩⟩
  suffices h' : ∀ m k, k + m = n → ∀ f : tensorPow K k ⊗ Z ⟶ N.obj (iterateObj R X m),
      tensorPowMap φ k ▷ Z ≫ f ≫ N.map (iterateMap ρ X m) = 0 from
    (_ ≫= (f ≫= N.map_id X).trans (Category.comp_id f)).symm.trans (h' 0 n (Nat.add_zero n) f)
  clear f
  intro m k hm
  induction k generalizing m with
  | zero =>
    obtain rfl : m = n := (Nat.zero_add m).symm.trans hm
    exact fun f => ((id_whiskerRight _ Z =≫ _).trans (Category.id_comp _)).trans
      (((Iso.inv_comp_eq _).mp ((Category.assoc _ _ _).symm.trans (hg ((λ_ Z).inv ≫ f)))).trans
        comp_zero)
  | succ k ih =>
    intro f
    obtain ⟨i, b, b', g, ⟨s⟩⟩ := hz k
    let i₁ : (P i).obj b ≅ tensorPow K' k ⊗ Z := Arrow.leftFunc.mapIso s
    let i₂ : (P i).obj b' ≅ tensorPow K k ⊗ Z := Arrow.rightFunc.mapIso s
    have hs : i₁.hom ≫ tensorPowMap φ k ▷ Z = (P i).map g ≫ i₂.hom := s.hom.w
    let i₃ := whiskerLeftIso K i₂ ≪≫ (α_ K (tensorPow K k) Z).symm
    obtain ⟨p, hp⟩ := h b' (i₃.hom ≫ f)
    have h₁ : (P i).map g ≫ p ≫ N.map (iterateMap ρ X (m + 1)) = 0 := by
      rw [← i₂.hom_inv_id_assoc p, Category.assoc, ← reassoc_of% hs]
      exact (i₁.hom ≫= ih (m + 1) (by omega) (i₂.inv ≫ p)).trans comp_zero
    refine (cancel_epi (whiskerLeftIso K' i₁ ≪≫ (α_ K' (tensorPow K' k) Z).symm).hom).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((comp_tensorHom_whiskerRight φ hs =≫ _).trans ?_)
    exact (Category.assoc _ _ _).trans ((_ ≫= (Category.assoc _ _ _).symm).trans
      ((hp g (iterateMap ρ X m) h₁).trans comp_zero.symm))

end SatakeTheory.CoarseFunctor

namespace CategoryTheory.HasPush

open CartesianMonoidalCategory GradedSystem SatakeTheory.CoarseFunctor TensorPullback

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  [CartesianMonoidalCategory S] [BraidedCategory S] {U A : S} [MonObj U] [IsCommMonObj U]
  {D : Type*} [Category* D] [HasZeroMorphisms D] {E : D ⥤ 𝒜 U} [E.IsEquivalence]
  [HasConvolution F U] {d : A ⟶ U} (hA : ∀ c : 𝒜 A, HasPush F d c E) {κ : Type*} {B : κ → S}
  {b : ∀ j, B j ⟶ U} (hB : ∀ j (a : 𝒜 (B j)), HasPush F (b j) a E) {e : κ → κ}
  {t : ∀ j, B (e j) ⟶ A} {t₁ : ∀ j, B (e j) ⟶ B j}
  (hV : ∀ j, IsLimit (BinaryFan.mk (t j) (t₁ j))) (hm : ∀ j, (t j ≫ d) * (t₁ j ≫ b j) = b (e j))
  {C : Type*} [Category* C] {N : C ⥤ D} {R R' : C ⥤ C} {c c' : 𝒜 A}
  {θ : CouniversalArrows F t t₁ b (fun j => b (e j)) (N ⋙ E) c R}
  {θ' : CouniversalArrows F t t₁ b (fun j => b (e j)) (N ⋙ E) c' R'} {φ : c' ⟶ c} {ρ : R ⟶ R'}
  (hρ : ∀ X, θ'.IsMap θ φ (ρ.app X))

include hV hm hρ in
/-- **Powers of maps of pushforwards vanish on the values of a functor** if the iterates of the
transformation that corresponds to the map do. -/
theorem tensorPowMap_pushFunctor_comp_eq_zero [HasZeroMorphisms C] [N.PreservesZeroMorphisms]
    [R'.PreservesZeroMorphisms] {n : ℕ} {j : κ} {a : 𝒜 (B j)} {X : C}
    (hg : ∀ g : (pushFunctor (hB j)).obj a ⟶ N.obj (iterateObj R X n),
      g ≫ N.map (iterateMap ρ X n) = 0) :
    letI := convolution F E
    ∀ f : tensorPow ((pushFunctor hA).obj c) n ⊗ (pushFunctor (hB j)).obj a ⟶ N.obj X,
      tensorPowMap ((pushFunctor hA).map φ) n ▷ (pushFunctor (hB j)).obj a ≫ f = 0 := by
  let := convolution F E
  refine tensorPowMap_whiskerRight_comp_eq_zero (P := fun j => pushFunctor (hB j))
    (fun {j a a'} f => ?_) (fun {j} a X f => ?_) hg
  · obtain ⟨l, hl⟩ := exists_pushFunctor_prodIso hA (hB j) (hV j) (hm j) (hB (e j))
    exact ⟨e j, _, _, (F.map (t j)).map φ ⊗ₘ (F.map (t₁ j)).map f,
      ⟨Arrow.isoMk (l c' a) (l c a') (hl φ f).symm⟩⟩
  · obtain ⟨g, rfl⟩ := ((hA c).couniversalEquiv (hB j a) (hV j) (hm j) (θ.arrow j X)
      (θ.bijective j X a)).surjective f
    refine ⟨g, fun {a'} z X' σ h => ?_⟩
    have h₂ := couniversalEquiv_pushFunctor_map_comp hA (hB j) (hV j) (hm j) φ z
      (θ'.bijective j X' a') (θ.bijective j X' a) (hρ X' j) (g ≫ N.map (R.map σ))
    have h₃ := (hA c).couniversalEquiv_comp (hB j a) (hV j) (hm j) (θ.bijective j X a)
      (θ.bijective j X' a) (θ.natural j σ) g
    have h₄ := (hA c').couniversalEquiv_comp (hB j a') (hV j) (hm j) (θ'.bijective j X' a')
      (θ'.bijective j X' a') (θ'.natural j (0 : X' ⟶ X')) 0
    rw [zero_comp, N.map_zero, comp_zero] at h₄
    refine (_ ≫= h₃.symm).trans (h₂.symm.trans ((congrArg _ (Eq.trans ?_ h)).trans h₄))
    rw [N.map_comp]
    exact _ ≫= Category.assoc _ _ _

end CategoryTheory.HasPush
