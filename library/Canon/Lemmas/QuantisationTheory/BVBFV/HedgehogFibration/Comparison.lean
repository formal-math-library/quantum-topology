/-
Hedgehog fibrations of odd symplectic vector spaces, linear and as manifolds.
-/
import Canon.Lemmas.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Brackets
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Products
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Hedgehog

/-!
# Hedgehog fibrations of odd symplectic vector spaces

A linear map of odd symplectic vector spaces is a hedgehog fibration in the linear sense, a product
of vector spaces, if and only if it is one of odd symplectic manifolds, where the local products may
be given by any changes of coordinates.

## Main results

* `QuantisationTheory.BVBFV.isProduct_of_linearEquiv`
* `QuantisationTheory.BVBFV.isHedgehog_iff_isHedgehogFibration`
-/

open TopologicalSpace Supermanifold Module BVBFV

universe u

noncomputable section

namespace QuantisationTheory.BVBFV

variable {V V' F : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] [∀ g, AddCommGroup (F g)]
  [∀ g, Module ℝ (F g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
  {b'' : ∀ g h, F g →ₗ[ℝ] F h →ₗ[ℝ] ℝ} {Y Y' Z T : Supermanifold.{0}}
  {s : OddSymplecticStructure Y} {s' : OddSymplecticStructure Y'} {t : OddSymplecticStructure Z}
  {l : ∀ g, Dual ℝ (V g) →ₗ[ℝ] Y.functions ⊤} {l' : ∀ g, Dual ℝ (V' g) →ₗ[ℝ] Y'.functions ⊤}
  {m : ∀ g, Dual ℝ (F g) →ₗ[ℝ] Z.functions ⊤}

/-- Morphisms to a vector space are equal if the pullbacks of the linear forms are. -/
theorem IsVectorSpace.hom_ext (hY : IsVectorSpace b s l) {f g : Hom T Y}
    (h : ∀ i a, f.onGlobal (l i a) = g.onGlobal (l i a)) : f = g :=
  (hY.existsUnique (fun i => g.onGlobal.toAlgHom.toLinearMap ∘ₗ l i) fun i a => by
    refine (g.onGlobal.map_parity _).symm.trans ((congrArg _ (hY.parity i a)).trans ?_)
    exact map_smul g.onGlobal.toAlgHom _ _).unique h fun _ _ => rfl

/-- A vector space has a point. -/
theorem IsVectorSpace.nonempty (hY : IsVectorSpace b s l) : Nonempty Y.space := by
  obtain ⟨f, -⟩ := hY.existsUnique (T := superDomain 0 0 ⊤) 0 fun i a => by
    rw [Pi.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  exact ⟨f ⟨0, trivial⟩⟩

theorem IsVectorSpace.bracket_eq (hY : IsVectorSpace b s l) {g g' h h' : ℤ} (hg : g + g' = -1)
    (hh : h + h' = -1) (v : V g) (w : V h) : s.bracket ⊤ (l g' (b g g' v)) (l h' (b h h' w)) =
      algebraMap ℝ _ ((-1) ^ (g + 1) * b g h v w) := by
  obtain rfl : g' = -1 - g := by omega
  obtain rfl : h' = -1 - h := by omega
  exact hY.bracket g h v w

/-- Every linear form is given by a vector. -/
theorem exists_linearForm_eq (hb : IsOddSymplectic b) (i : ℤ) (a : Dual ℝ (V i)) :
    ∃ v : V (-1 - i), b (-1 - i) i v = a :=
  ⟨dualVector b i a, LinearMap.ext fun w =>
    (hb.2.2.2.1 _ _ _ _).trans ((hb.dualVector_spec i a).1 w)⟩

section Adjoint

variable {π : ∀ g, V g →ₗ[ℝ] V' g} {Φ : ∀ g, V' g →ₗ[ℝ] V g} {f : Hom Y Y'}
  (hf : ∀ g a, f.onGlobal (l' g a) = l g (a ∘ₗ π g))
  (hΦ : ∀ g h x v, b g h (Φ g x) v = b' g h x (π h v))

include hf hΦ in
theorem onGlobal_form (g h : ℤ) (x : V' g) :
    f.onGlobal (l' h (b' g h x)) = l h (b g h (Φ g x)) :=
  (hf _ _).trans (congrArg (l h) (LinearMap.ext fun v => (hΦ g h x v).symm))

include hf hΦ in
/-- A linear map whose adjoint keeps the forms keeps degrees and brackets. -/
theorem isCompatible_of_adjoint (hb' : IsOddSymplectic b') (hY : IsVectorSpace b s l)
    (hY' : IsVectorSpace b' s' l') (h : ∀ g h x y, b g h (Φ g x) (Φ h y) = b' g h x y) :
    IsCompatible s s' f :=
  hY'.isCompatible hb' s (fun i a => by rw [hf, hY.euler]) fun i a j c => by
    obtain ⟨x, rfl⟩ := exists_linearForm_eq hb' i a
    obtain ⟨y, rfl⟩ := exists_linearForm_eq hb' j c
    rw [onGlobal_form hf hΦ, onGlobal_form hf hΦ, hY.bracket_eq (by ring) (by ring),
      hY'.bracket_eq (by ring) (by ring), h]
    exact (f.onGlobal.toAlgHom.commutes _).symm

end Adjoint

/-- **The product of two odd symplectic vector spaces is their product as manifolds.** -/
theorem isProduct_of_linearEquiv (hb' : IsOddSymplectic b')
    (hb'' : IsOddSymplectic b'') (hY : IsVectorSpace b s l) (hY' : IsVectorSpace b' s' l')
    (hZ : IsVectorSpace b'' t m) (φ : ∀ g, V g ≃ₗ[ℝ] V' g × F g)
    (hφ : ∀ g h v w, b g h v w = b' g h (φ g v).1 (φ h w).1 + b'' g h (φ g v).2 (φ h w).2)
    {f : Hom Y Y'} {q : Hom Y Z}
    (hf : ∀ g a, f.onGlobal (l' g a) = l g (a ∘ₗ .fst ℝ _ _ ∘ₗ (φ g).toLinearMap))
    (hq : ∀ g a, q.onGlobal (m g a) = l g (a ∘ₗ .snd ℝ _ _ ∘ₗ (φ g).toLinearMap)) :
    IsProduct s s' t f q := by
  let Φ : ∀ g, V' g →ₗ[ℝ] V g := fun g => (φ g).symm.toLinearMap ∘ₗ .inl ℝ _ _
  let Ψ : ∀ g, F g →ₗ[ℝ] V g := fun g => (φ g).symm.toLinearMap ∘ₗ .inr ℝ _ _
  have hΦ : ∀ g h x v, b g h (Φ g x) v = b' g h x ((φ h v).1) := fun g h x v => by simp [hφ, Φ]
  have hΨ : ∀ g h x v, b g h (Ψ g x) v = b'' g h x ((φ h v).2) := fun g h x v => by simp [hφ, Ψ]
  refine ⟨fun {T} a c => ?_, isCompatible_of_adjoint hf hΦ hb' hY hY' fun g h x y => ?_,
    isCompatible_of_adjoint hq hΨ hb'' hY hZ fun g h x y => ?_, fun hU hW =>
      hY'.bracket_pullTo_eq_zero hb' hb'' hZ s (fun i a j c => ?_) hU hW⟩
  · let n : ∀ g, Dual ℝ (V g) →ₗ[ℝ] T.functions ⊤ := fun g =>
      a.onGlobal.toAlgHom.toLinearMap ∘ₗ l' g ∘ₗ (Φ g).dualMap +
        c.onGlobal.toAlgHom.toLinearMap ∘ₗ m g ∘ₗ (Ψ g).dualMap
    have hn : ∀ g α, n g α = a.onGlobal (l' g (α ∘ₗ Φ g)) + c.onGlobal (m g (α ∘ₗ Ψ g)) :=
      fun _ _ => rfl
    obtain ⟨k, hk, -⟩ := hY.existsUnique n fun g α => by
      rw [hn, map_add, ← a.onGlobal.map_parity, ← c.onGlobal.map_parity, hY'.parity, hZ.parity,
        smul_add]
      exact congrArg₂ (· + ·) (map_smul a.onGlobal.toAlgHom _ _) (map_smul c.onGlobal.toAlgHom _ _)
    refine ⟨k, ⟨hY'.hom_ext fun g α => ?_, hZ.hom_ext fun g α => ?_⟩, fun k' hk' =>
      hY.hom_ext fun g α => ?_⟩
    · have h₁ : (α ∘ₗ .fst ℝ _ _ ∘ₗ (φ g).toLinearMap) ∘ₗ Φ g = α := by ext; simp [Φ]
      have h₂ : (α ∘ₗ .fst ℝ _ _ ∘ₗ (φ g).toLinearMap) ∘ₗ Ψ g = 0 := by ext; simp [Ψ]
      rw [onGlobal_comp, hf, hk, hn, h₁, h₂, map_zero (m g)]
      exact (congrArg _ (map_zero c.onGlobal.toAlgHom)).trans (add_zero _)
    · have h₁ : (α ∘ₗ .snd ℝ _ _ ∘ₗ (φ g).toLinearMap) ∘ₗ Φ g = 0 := by ext; simp [Φ]
      have h₂ : (α ∘ₗ .snd ℝ _ _ ∘ₗ (φ g).toLinearMap) ∘ₗ Ψ g = α := by ext; simp [Ψ]
      rw [onGlobal_comp, hq, hk, hn, h₁, h₂, map_zero (l' g)]
      exact (congrArg (· + _) (map_zero a.onGlobal.toAlgHom)).trans (zero_add _)
    · obtain ⟨rfl, rfl⟩ := hk'
      rw [hk, hn, onGlobal_comp, onGlobal_comp, hf, hq]
      refine Eq.trans (congrArg (fun β => k'.onGlobal (l g β)) ?_)
        ((congrArg k'.onGlobal (map_add (l g) _ _)).trans (map_add k'.onGlobal.toAlgHom _ _))
      ext v
      simp [Φ, Ψ, ← map_add]
  · rw [hΦ]
    simp [Φ]
  · rw [hΨ]
    simp [Ψ]
  · obtain ⟨x, rfl⟩ := exists_linearForm_eq hb' i a
    obtain ⟨y, rfl⟩ := exists_linearForm_eq hb'' j c
    rw [onGlobal_form hf hΦ, onGlobal_form hq hΨ, hY.bracket_eq (by ring) (by ring), hΨ]
    simp [Φ]

/-- A linear map of odd symplectic spaces has an adjoint. -/
theorem exists_adjoint (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    (π : ∀ g, V g →ₗ[ℝ] V' g) :
    ∃ Φ : ∀ g, V' g →ₗ[ℝ] V g, ∀ g h x v, b g h (Φ g x) v = b' g h x (π h v) := by
  have hi (g : ℤ) : Function.Bijective (b g (-1 - g)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => hb.2.2.2.2 g v fun h w => ?_, fun a => ?_⟩
    · by_cases hg : g + h = -1
      · obtain rfl : h = -1 - g := by omega
        exact LinearMap.congr_fun hv w
      · rw [hb.2.2.1 g h hg]
        rfl
    · obtain ⟨w, hw⟩ := hb.exists_pairing_eq (g := -1 - g) (h := g) (by ring) a
      exact ⟨w, LinearMap.ext fun v => (hb.2.2.2.1 _ _ _ _).trans (hw v)⟩
  refine ⟨fun g => (LinearEquiv.ofBijective _ (hi g)).symm.toLinearMap ∘ₗ (π (-1 - g)).dualMap ∘ₗ
    b' g (-1 - g), fun g h x v => ?_⟩
  by_cases hg : g + h = -1
  · obtain rfl : h = -1 - g := by omega
    exact LinearMap.congr_fun ((LinearEquiv.ofBijective _ (hi g)).apply_symm_apply _) v
  · rw [hb.2.2.1 g h hg, hb'.2.2.1 g h hg]
    rfl

/-- A hedgehog fibration keeps the brackets over some open set with a point. -/
theorem IsHedgehogFibration.exists_bracket_eq {f : Hom Y Y'} (h : IsHedgehogFibration s s' f)
    [Nonempty Y'.space] : ∃ O : Opens Y.space, (∃ x, x ∈ O) ∧ ∀ a c,
      Y.restrict (le_top : O ≤ ⊤) (s.bracket ⊤ (f.onGlobal a) (f.onGlobal c)) =
        Y.restrict le_top (f.onGlobal (s'.bracket ⊤ a c)) := by
  obtain ⟨hs, Z, t, ι, U, q, hU, hq, -⟩ := h
  obtain ⟨y⟩ := ‹Nonempty Y'.space›
  obtain ⟨i, hi⟩ := hU y
  obtain ⟨x, rfl⟩ := hs y
  have e (a) : (overOpen f (U i)).pullback ⊤ (Y'.restrict le_top a) =
      Y.restrict le_top (f.onGlobal a) :=
    (pullback_overOpen f _ _ _).trans (pullTo_restrict_top f _ a)
  refine ⟨subImage (Opens.comap (overOpen f (U i)).toContinuousMap ⊤),
    ⟨x, ⟨x, hi⟩, trivial, rfl⟩, fun a c => ?_⟩
  refine (s.bracket_restrict _ _ _).symm.trans ?_
  rw [← e, ← e, ← e]
  exact ((hq i).left.bracket ⊤ _ _).trans (congrArg _ (s'.bracket_restrict _ _ _))

/-- **Linear hedgehog fibrations are those that are linear.**  Let `f` be the morphism of odd
symplectic manifolds that a linear map `π` of odd symplectic vector spaces gives.  Then `π` is a
hedgehog fibration in the linear sense, the projection of a product of vector spaces, if and only if
`f` is a hedgehog fibration of odd symplectic manifolds. -/
theorem isHedgehog_iff_isHedgehogFibration (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    (hY : IsVectorSpace b s l) (hY' : IsVectorSpace b' s' l') {π : ∀ g, V g →ₗ[ℝ] V' g}
    {f : Hom Y Y'} (hf : ∀ g a, f.onGlobal (l' g a) = l g (a ∘ₗ π g)) :
    IsHedgehog b b' π ↔ IsHedgehogFibration s s' f := by
  constructor
  · rintro ⟨F, _, _, b'', φ, hb'', hφ, hbφ⟩
    obtain ⟨n, d, m, hZ, -⟩ := exists_isVectorSpace hb''
    obtain ⟨q, hq, -⟩ := hZ.existsUnique
      (fun g => l g ∘ₗ (LinearMap.snd ℝ _ _ ∘ₗ (φ g).toLinearMap).dualMap) fun g a => hY.parity g _
    obtain ⟨z⟩ := hZ.nonempty
    refine (isProduct_of_linearEquiv hb' hb'' hY hY' hZ φ hbφ (fun g a => ?_)
      hq).isHedgehogFibration z
    rw [hf]
    exact congrArg (fun k => l g (a ∘ₗ k)) (LinearMap.ext fun v => (hφ g v).symm)
  · intro h
    have := hY'.nonempty
    obtain ⟨O, ⟨x₀, hx₀⟩, hO⟩ := h.exists_bracket_eq
    obtain ⟨Φ, hΦ⟩ := exists_adjoint hb hb' π
    refine (isHedgehog_iff_exists_adjoint hb hb').2 ⟨Φ, fun g h x y => ?_, hΦ⟩
    have h₁ := hO (l' (-1 - g) (b' g _ x)) (l' (-1 - h) (b' h _ y))
    rw [onGlobal_form hf hΦ, onGlobal_form hf hΦ, hY.bracket, hY'.bracket] at h₁
    let ψ : Y.functions ⊤ →ₐ[ℝ] ℝ := (Y.evalAt (⟨x₀, hx₀⟩ : O)).comp (Y.restrict le_top).toAlgHom
    exact mul_left_cancel₀ (zpow_ne_zero (g + 1) (neg_ne_zero.2 one_ne_zero))
      ((ψ.commutes _).symm.trans ((congrArg (Y.evalAt ⟨x₀, hx₀⟩) h₁).trans
        ((ψ.comp f.onGlobal.toAlgHom).commutes _)))

end QuantisationTheory.BVBFV
