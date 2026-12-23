import Canon.Lemmas.SatakeTheory.Unique.PowerMaps
import Canon.Lemmas.SatakeTheory.Unique.RootTorsors

/-!
# Endomorphisms of the trivial torsors of the multiplicative group

A functor from the trivial torsors of the multiplicative group to themselves over the algebras
raises the automorphisms to a power.  If it is injective on the automorphisms over an algebraically
closed field of characteristic zero, the power is one or minus one, and the functor is bijective on
maps.

## Main definitions

* `SatakeTheory.torsorLoop`: the automorphism of a trivial torsor of a group element.

## Main results

* `SatakeTheory.bijective_map_of_torsorLoop`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The automorphism of a trivial torsor given by a group element. -/
def torsorLoop {H : Type u} [CommRing H] [HopfAlgebra k H] (R : CommAlgCat.{u} k)
    (g : (affineGroupFunctor k H).obj R) :
    (Translation.torsor R : TrivialTorsors k H) ⟶ Translation.torsor R :=
  ⟨𝟙 R, g, rfl⟩

variable {c : TrivialTorsors k (AddMonoidAlgebra k ℤ) ⥤ TrivialTorsors k (AddMonoidAlgebra k ℤ)}

/-- **A functor over the algebras that is injective on automorphisms over the field is bijective on
maps.** -/
theorem bijective_map_of_torsorLoop [IsAlgClosed k] [CharZero k]
    (hc : c ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).p =
      (ClassicalPrestack.classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).p)
    (h : ∀ g, c.map (torsorLoop (CommAlgCat.of k k) g) = 𝟙 _ → g = 1)
    (a b : TrivialTorsors k (AddMonoidAlgebra k ℤ)) :
    Function.Bijective fun f : a ⟶ b => c.map f := by
  let G := affineGroupFunctor k (AddMonoidAlgebra k ℤ)
  obtain ⟨x, h₁, h₂, rfl⟩ := exists_eq_cocycleTorsors hc
  let e : ∀ R : CommAlgCat.{u} k, G.obj R ≃* Rˣ := fun R =>
    MulEquiv.ofBijective (characterValue 1 R) ⟨characterValue_one_injective,
      exists_characterValue_one⟩
  have he : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) g, e S (G.map f g) =
      Units.map f.hom.toRingHom.toMonoidHom (e R g) := fun f g => characterValue_map 1 f g
  let y : ∀ {a b : TrivialTorsors k (AddMonoidAlgebra k ℤ)}, (a ⟶ b) → b.baseˣ := fun {_ b} f =>
    e b.base (x f)
  have y₂ : ∀ {a b d : TrivialTorsors k (AddMonoidAlgebra k ℤ)} (f : a ⟶ b) (g : b ⟶ d),
      y (f ≫ g) = y g * Units.map g.base.hom.toRingHom.toMonoidHom (y f) := fun {_ _ d} f g =>
    (congrArg (e d.base) (h₂ f g)).trans ((map_mul (e d.base) _ _).trans
      (congrArg (e d.base (x g) * ·) (he g.base _)))
  -- the automorphisms are raised to a power
  let θ : ∀ R : CommAlgCat.{u} k, Rˣ →* Rˣ := fun R =>
    { toFun := fun u => y (torsorLoop R ((e R).symm u))
      map_one' := by
        rw [map_one]
        exact (congrArg (e R) (h₁ (Translation.torsor R))).trans (map_one (e R))
      map_mul' := fun u v => by
        have e₁ : torsorLoop R ((e R).symm (u * v)) =
            torsorLoop R ((e R).symm v) ≫ torsorLoop R ((e R).symm u) :=
          ActedFunctor.QuotientPoint.Hom.ext (Category.comp_id _).symm
            ((map_mul _ u v).trans (congrArg ((e R).symm u * ·)
              (congrArg (fun t => t ((e R).symm v)) (G.map_id R)).symm))
        rw [e₁, y₂]
        exact congrArg (_ * ·) (Units.ext rfl) }
  let t : ∀ {a b : TrivialTorsors k (AddMonoidAlgebra k ℤ)}, (a.base ⟶ b.base) → (a ⟶ b) :=
    fun f => ⟨f, 1, rfl⟩
  have hid : ∀ {R : CommAlgCat.{u} k} (u : Rˣ),
      Units.map (𝟙 R : R ⟶ R).hom.toRingHom.toMonoidHom u = u := fun u => Units.ext rfl
  have ht : ∀ {a b : TrivialTorsors k (AddMonoidAlgebra k ℤ)} (φ : a.base ⟶ b.base) g,
      y (⟨φ, g, rfl⟩ : a ⟶ b) = θ b.base (e b.base g) * y (t φ : a ⟶ b) := by
    intro a b φ g
    have e₁ : (⟨φ, g, rfl⟩ : a ⟶ b) = (t φ : a ⟶ b) ≫ torsorLoop b.base g :=
      ActedFunctor.QuotientPoint.Hom.ext (Category.comp_id _).symm
        ((mul_one g).symm.trans (congrArg (g * ·) (map_one (G.map (𝟙 b.base)).hom).symm))
    rw [e₁]
    refine (y₂ _ _).trans (congrArg₂ (· * ·) ?_ (hid _))
    exact congrArg (fun g => y (torsorLoop b.base g)) ((e b.base).symm_apply_apply g).symm
  have hθ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (u : Rˣ),
      θ S (Units.map f.hom.toRingHom.toMonoidHom u) =
        Units.map f.hom.toRingHom.toMonoidHom (θ R u) := by
    intro R S f u
    let g := (e R).symm u
    have e₁ : torsorLoop R g ≫ (t f : Translation.torsor R ⟶ Translation.torsor S) =
        ⟨f, G.map f g, rfl⟩ :=
      ActedFunctor.QuotientPoint.Hom.ext (Category.id_comp f) (one_mul (G.map f g))
    have e₂ := (y₂ _ _).symm.trans ((congrArg y e₁).trans 
      (ht (a := Translation.torsor R) (b := Translation.torsor S) f (G.map f g)))
    rw [mul_comm] at e₂
    exact (congrArg (θ S) ((he f g).trans (congrArg _ ((e R).apply_symm_apply u)))).symm.trans
      (mul_right_cancel e₂).symm
  obtain ⟨n, hn⟩ := exists_zpow_of_natural hθ
  have hn₁ : n = 1 ∨ n = -1 := zpow_eq_one_or_neg_one (k := k) fun u hu => by
    have hu' : y (torsorLoop (CommAlgCat.of k k) ((e _).symm u)) = 1 :=
      (hn (CommAlgCat.of k k) u).trans hu
    have := h ((e _).symm u) (ActedFunctor.QuotientPoint.Hom.ext rfl
      ((e (CommAlgCat.of k k)).injective (hu'.trans (map_one (e _)).symm)))
    exact ((e _).symm_apply_eq.1 this).trans (map_one (e _))
  have hn₂ : n * n = 1 := by rcases hn₁ with rfl | rfl <;> rfl
  have hn₃ : ∀ {R : CommAlgCat.{u} k} (u : Rˣ), θ R (θ R u) = u := fun u => by
    rw [hn, hn, ← zpow_mul, hn₂, zpow_one]
  refine ⟨fun ⟨φ, g, _⟩ ⟨φ', g', _⟩ hf => ?_, fun ⟨φ, g, _⟩ => ?_⟩
  · obtain rfl : φ = φ' := congrArg ActedFunctor.QuotientPoint.Hom.base hf
    have e₁ := congrArg (fun m => e b.base (ActedFunctor.QuotientPoint.Hom.elem m)) hf
    have e₂ := mul_right_cancel ((ht φ g).symm.trans (e₁.trans (ht φ g')))
    have e₃ : g = g' := (e b.base).injective ((hn₃ _).symm.trans ((congrArg _ e₂).trans (hn₃ _)))
    exact ActedFunctor.QuotientPoint.Hom.ext rfl e₃
  · have key : ∀ (φ : a.base ⟶ b.base) (g : G.obj b.base),
        ∃ g', y (⟨φ, g', rfl⟩ : a ⟶ b) = e b.base g := fun φ g =>
      ⟨(e b.base).symm (θ b.base (e b.base g * (y (t φ : a ⟶ b))⁻¹)), by
        rw [ht, (e b.base).apply_symm_apply, hn₃, inv_mul_cancel_right]⟩
    obtain ⟨g', hg'⟩ := key φ g
    exact ⟨⟨φ, g', rfl⟩, ActedFunctor.QuotientPoint.Hom.ext rfl ((e b.base).injective hg')⟩

end SatakeTheory

end
