/-
Dimension shifting for maps of group homology along a homomorphism of groups.
-/
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Dimension shifting

A morphism from a short exact sequence of representations of `G` to one of `H` along
`φ : G →* H`, whose middle terms have no homology in degree `n + 1`, carries bijectivity of the
first map in degree `n` and injectivity of the second to bijectivity of the third in degree
`n + 1`.  The same input identifies two endomorphisms of one sequence.
-/

open CategoryTheory Limits groupHomology

noncomputable section

namespace StableMappingClass.GroupStability

variable {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
  {X : ShortComplex (Rep.{0} k G)} {Y : ShortComplex (Rep.{0} k H)}
  (hX : X.ShortExact) (hY : Y.ShortExact)
  (t₁ : X.X₁ ⟶ Rep.res φ Y.X₁) (t₂ : X.X₂ ⟶ Rep.res φ Y.X₂) (t₃ : X.X₃ ⟶ Rep.res φ Y.X₃)
  (h₁₂ : t₁ ≫ (Rep.resFunctor φ).map Y.f = X.f ≫ t₂)
  (h₂₃ : t₂ ≫ (Rep.resFunctor φ).map Y.g = X.g ≫ t₃)

/-- The morphism of the short complexes of chains. -/
def chainsMorphism : X.map (chainsFunctor k G) ⟶ Y.map (chainsFunctor k H) where
  τ₁ := chainsMap φ t₁
  τ₂ := chainsMap φ t₂
  τ₃ := chainsMap φ t₃
  comm₁₂ := by
    change chainsMap φ t₁ ≫ chainsMap (MonoidHom.id H) Y.f =
      chainsMap (MonoidHom.id G) X.f ≫ chainsMap φ t₂
    erw [← chainsMap_comp φ (MonoidHom.id H) t₁ Y.f, ← chainsMap_comp (MonoidHom.id G) φ X.f t₂]
    exact chainsMap_congr rfl (congrArg (fun f => f.hom.toLinearMap) h₁₂)
  comm₂₃ := by
    change chainsMap φ t₂ ≫ chainsMap (MonoidHom.id H) Y.g =
      chainsMap (MonoidHom.id G) X.g ≫ chainsMap φ t₃
    erw [← chainsMap_comp φ (MonoidHom.id H) t₂ Y.g, ← chainsMap_comp (MonoidHom.id G) φ X.g t₃]
    exact chainsMap_congr rfl (congrArg (fun f => f.hom.toLinearMap) h₂₃)

include h₁₂ h₂₃ in
/-- The connecting homomorphism is natural along a homomorphism of groups. -/
theorem δ_map (n : ℕ) :
    δ hX (n + 1) n rfl ≫ map φ t₁ n = map φ t₃ (n + 1) ≫ δ hY (n + 1) n rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (chainsMorphism φ t₁ t₂ t₃ h₁₂ h₂₃)
    (map_chainsFunctor_shortExact hX) (map_chainsFunctor_shortExact hY) (n + 1) n rfl

include h₁₂ in
/-- The square of the first two maps. -/
theorem map_f_map (n : ℕ) :
    map φ t₁ n ≫ map (MonoidHom.id H) Y.f n = map (MonoidHom.id G) X.f n ≫ map φ t₂ n := by
  rw [← map_comp, ← map_comp]
  exact map_congr rfl (congrArg (fun f => f.hom.toLinearMap) h₁₂) n

include hX hY h₁₂ h₂₃ in
/-- **Dimension shift.** -/
theorem bijective_map_succ (n : ℕ) (hX₂ : IsZero (groupHomology X.X₂ (n + 1)))
    (hY₂ : IsZero (groupHomology Y.X₂ (n + 1)))
    (b₁ : Function.Bijective (map φ t₁ n)) (b₂ : Function.Injective (map φ t₂ n)) :
    Function.Bijective (map φ t₃ (n + 1)) := by
  have injX : Function.Injective (δ hX (n + 1) n rfl) :=
    (ModuleCat.mono_iff_injective _).1 (mono_δ_of_isZero hX n hX₂)
  have injY : Function.Injective (δ hY (n + 1) n rfl) :=
    (ModuleCat.mono_iff_injective _).1 (mono_δ_of_isZero hY n hY₂)
  have sq : ∀ x, map φ t₁ n (δ hX (n + 1) n rfl x) = δ hY (n + 1) n rfl (map φ t₃ (n + 1) x) :=
    fun x => congrArg (fun f => f.hom x) (δ_map φ hX hY t₁ t₂ t₃ h₁₂ h₂₃ n)
  refine ⟨fun x x' h => injX (b₁.1 ?_), fun y => ?_⟩
  · rw [sq, sq, h]
  obtain ⟨z, hz⟩ := b₁.2 (δ hY (n + 1) n rfl y)
  have hz' : map (MonoidHom.id G) X.f n z = 0 := by
    refine b₂ ?_
    rw [map_zero]
    refine Eq.trans (congrArg (fun f => f.hom z) (map_f_map φ t₁ t₂ h₁₂ n)).symm ?_
    change map (MonoidHom.id H) Y.f n (map φ t₁ n z) = 0
    rw [hz]
    exact (ShortComplex.moduleCat_zero_apply (mapShortComplex₁ hY (i := n + 1) rfl) y)
  obtain ⟨x, hx⟩ :=
    (ShortComplex.moduleCat_exact_iff _).1 (mapShortComplex₁_exact hX (i := n + 1) rfl) z hz'
  refine ⟨x, injY ?_⟩
  refine (sq x).symm.trans (Eq.trans ?_ hz)
  exact congrArg _ hx

include hX hY h₁₂ h₂₃ in
/-- Two endomorphisms of one sequence along `φ` that agree on the first term in degree `n` agree
on the third in degree `n + 1`. -/
theorem map_succ_eq {φ' : G →* H} {t₁' : X.X₁ ⟶ Rep.res φ' Y.X₁} {t₂' : X.X₂ ⟶ Rep.res φ' Y.X₂}
    {t₃' : X.X₃ ⟶ Rep.res φ' Y.X₃}
    (h₁₂' : t₁' ≫ (Rep.resFunctor φ').map Y.f = X.f ≫ t₂')
    (h₂₃' : t₂' ≫ (Rep.resFunctor φ').map Y.g = X.g ≫ t₃')
    (n : ℕ) (hY₂ : IsZero (groupHomology Y.X₂ (n + 1)))
    (e : map φ t₁ n = map φ' t₁' n) :
    map φ t₃ (n + 1) = map φ' t₃' (n + 1) := by
  have := mono_δ_of_isZero hY n hY₂
  rw [← cancel_mono (δ hY (n + 1) n rfl), ← δ_map φ hX hY t₁ t₂ t₃ h₁₂ h₂₃,
    ← δ_map φ' hX hY t₁' t₂' t₃' h₁₂' h₂₃', e]

end StableMappingClass.GroupStability
