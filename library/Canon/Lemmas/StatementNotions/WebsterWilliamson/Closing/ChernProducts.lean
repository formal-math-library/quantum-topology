import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Gerbe

/-!
# Sums and products of Chern classes

The Chern classes of the characters of a quotient stack are additive and commute.

## Main results

* `WebsterWilliamson.QuotientStack.gerbe.eq_zero_of_comp_chern`: the product with the Chern class of
  the new character of a trivial gerbe, times a character of the base, is injective.
* `WebsterWilliamson.QuotientStack.ChernClasses.chern_mul`: the class of a product of characters.
* `WebsterWilliamson.QuotientStack.ChernClasses.chern_comp_chern`: products of classes commute.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T U : QuotientStack k}

/-- Let the composite of two smooth maps be an affine bundle. Then the classes on the source of the
second map are restrictions. -/
theorem surjective_mapExtAddHom_of_isAffineBundle {ρ : Map T S} (hρ : ρ.IsSmooth) {σ : Map U T}
    (hσ : σ.IsSmooth) {ι : Type} [Finite ι] (h : (ρ.comp σ).IsAffineBundle ι)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) :
    Function.Surjective ((inverseImage hσ ℤ_[ℓ]).mapExtAddHom ((inverseImage hρ ℤ_[ℓ]).obj X)
      (constantSheaf F ℓ ∅ b) n) := by
  intro z
  obtain ⟨e, he⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ])
    (inverseImage_comp (F := F) hρ hσ h.isSmooth ℤ_[ℓ] rfl)
    (Iso.refl ((inverseImage hρ ℤ_[ℓ]).obj X)) (constantIso F hρ ℓ b) n
  obtain ⟨x, hx⟩ := (bijective_mapExtAddHom_constantSheaf h X ∅ b n).2 (e.symm z)
  exact ⟨_, (he x).trans (e.symm_apply_eq.1 hx.symm).symm⟩

section Restriction

variable {φ : Map S T} (hφ : φ.IsSmooth)

/-- The inverse image of a class between twists of the constant sheaf. -/
def twistMap (b b' : ℤ) (n : ℕ) :
    Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') n →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') n :=
  extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (constantIso F hφ ℓ b) (constantIso F hφ ℓ b') n

omit [IsAlgClosed F] in
theorem twistMap_comp {a b b' : ℤ} {m n p : ℕ}
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ a)
      (constantSheaf F ℓ ∅ b) m)
    (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') n) (h : m + n = p) :
    twistMap hφ a b' p (x.comp y h) = (twistMap hφ a b m x).comp (twistMap hφ b b' n y) h :=
  extMap_comp _ _ _ _ _ _ _

omit [IsAlgClosed F] in
theorem twistMap_sub {b b' : ℤ} {n : ℕ}
    (x y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') n) :
    twistMap hφ b b' n (x - y) = twistMap hφ b b' n x - twistMap hφ b b' n y :=
  map_sub _ _ _

omit [IsAlgClosed F] in
theorem twistMap_chern {χ : Character S} {χ' : Character T} {m : ℤ}
    (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g ^ m) {b b' : ℤ} (h : b + 1 = b') :
    twistMap hφ b b' 2 (c.chern χ' h) = m • c.chern χ h := by
  refine (extMap_apply ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) _).trans ?_
  rw [Ext.comp_assoc_of_third_deg_zero, c.map_chern @hφ hχ h]
  exact (map_zsmul ((Ext.mk₀ (constantIso F hφ ℓ b).inv).precomp _ (zero_add 2)) m _).trans
    (by simp)

omit [IsAlgClosed F] in
theorem twistMap_chern_one {χ' : Character T} {b b' : ℤ} (h : b + 1 = b') :
    twistMap hφ b b' 2 (c.chern χ' h) = c.chern (χ'.pullback φ) h :=
  (twistMap_chern c hφ (m := 1) (fun _ _ _ _ ↦ (zpow_one _).symm) h).trans (one_zsmul _)

end Restriction

section Gerbe

open gerbe

/-- The product with the Chern class of the new character of a trivial gerbe, divided by a character
of the base, is injective on the classes of inverse images. -/
theorem gerbe.eq_zero_of_comp_chern (χ : Character S)
    {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {P : Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])}
    (e : (inverseImage (isSmooth_projection S) ℤ_[ℓ]).obj X ≅ P) {b b' : ℤ} (hb : b + 1 = b')
    {n m : ℕ} (hm : n + 2 = m) (y : Ext P (constantSheaf F ℓ ∅ b) n)
    (hy : y.comp (c.chern (character S / χ.pullback (projection S)) hb) hm = 0) : y = 0 := by
  subst hm
  have h := ((isPuncture_splitting χ).surjective_iff c hb n).1
    (surjective_mapExtAddHom_of_isAffineBundle (isSmooth_projection S) _
      (isAffineBundle_projection_comp_splitting χ) X b' (n + 1)) ((Ext.mk₀ e.hom).comp y
        (zero_add n)) (by
          rw [Ext.comp_assoc (Ext.mk₀ e.hom) y _ (zero_add n) rfl (by omega), hy, Ext.comp_zero])
  rw [← Ext.mk₀_id_comp y, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀_assoc, h, Ext.comp_zero]

/-- The product with the Chern class of the new character of a trivial gerbe is injective on the
classes of inverse images. -/
theorem gerbe.eq_zero_of_comp_character {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {P : Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])}
    (e : (inverseImage (isSmooth_projection S) ℤ_[ℓ]).obj X ≅ P) {b b' : ℤ} (hb : b + 1 = b')
    {n m : ℕ} (hm : n + 2 = m) (y : Ext P (constantSheaf F ℓ ∅ b) n)
    (hy : y.comp (c.chern (character S) hb) hm = 0) : y = 0 := by
  have h : character S / (1 : Character S).pullback (projection S) = character S := div_one _
  exact eq_zero_of_comp_chern c (1 : Character S) e hb hm y (by rw [h, hy])

theorem Map.IsPuncture.twistMap_eq_zero_iff {σ : Map U T} {ψ : Character T} (h : σ.IsPuncture ψ)
    {a b b' : ℤ} (hb : b + 1 = b') {n m : ℕ} (hm : n + 2 = m)
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ a)
      (constantSheaf F ℓ ∅ b') m) : twistMap h.isSmooth a b' m x = 0 ↔
        ∃ y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ a)
          (constantSheaf F ℓ ∅ b) n, y.comp (c.chern ψ hb) hm = x := by
  subst hm
  exact (extMap_eq_zero_iff ℤ_[ℓ] (inverseImage h.isSmooth ℤ_[ℓ]) _).trans
    (h.mapExactFunctor_eq_zero_iff c hb x)

/-- The restriction of a Chern class to its line bundle without the zero section is zero. -/
theorem Map.IsPuncture.twistMap_chern {σ : Map U T} {ψ : Character T} (h : σ.IsPuncture ψ)
    {b b' : ℤ} (hb : b + 1 = b') : twistMap h.isSmooth b b' 2 (c.chern ψ hb) = 0 :=
  (h.twistMap_eq_zero_iff c hb (zero_add 2) _).2 ⟨Ext.mk₀ (𝟙 _), Ext.mk₀_id_comp _⟩

include c in
theorem Map.IsPuncture.eq_zero_of_twistMap {σ : Map U T} {ψ : Character T} (h : σ.IsPuncture ψ)
    {a b : ℤ} {x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantSheaf F ℓ ∅ a) (constantSheaf F ℓ ∅ b) 0}
    (hx : twistMap h.isSmooth a b 0 x = 0) : x = 0 :=
  (map_eq_zero_iff _ (h.bijective_zero c b).injective).1
    ((extMap_eq_zero_iff ℤ_[ℓ] (inverseImage h.isSmooth ℤ_[ℓ]) _).1 hx)

section Universal

variable {U₁ U₂ : QuotientStack k} {χ₁ χ₂ ψ : Character T} {σ₁ : Map U₁ T} (h₁ : σ₁.IsPuncture χ₁)
  {σ₂ : Map U₂ T} (h₂ : σ₂.IsPuncture χ₂) {δ : Map U T} (h₃ : δ.IsPuncture ψ)
  (hδ : χ₁.pullback δ = χ₂.pullback δ)

include h₁ h₂

include h₃ hδ in
/-- Let the Chern classes of two characters be free in the sense that the products with them are
injective on suitable line bundles without their zero sections. Then they commute. -/
theorem chern_comp_chern_of_isPuncture {b₀ b₁ b₂ : ℤ} (h : b₀ + 1 = b₁) (h' : b₁ + 1 = b₂) {n : ℕ}
    (hn : 2 + 2 = n)
    (i₁ : ∀ y : Ext (C := Sheaf (etaleTopology U₁ F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b₀)
      (constantSheaf F ℓ ∅ b₁) 2, y.comp (c.chern (χ₂.pullback σ₁) h') hn = 0 → y = 0)
    (i₃ : ∀ (b b' : ℤ) (hb : b + 1 = b') (n m : ℕ) (hm : n + 2 = m)
      (y : Ext (C := Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b₀)
        (constantSheaf F ℓ ∅ b) n), y.comp (c.chern (χ₂.pullback δ) hb) hm = 0 → y = 0) :
    (c.chern χ₁ h).comp (c.chern χ₂ h') hn = (c.chern χ₂ h).comp (c.chern χ₁ h') hn := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (c.chern χ₁ h).comp (c.chern χ₂ h') hn -
    (c.chern χ₂ h).comp (c.chern χ₁ h') hn := ⟨_, rfl⟩
  suffices γ = 0 from sub_eq_zero.1 (hγ.symm.trans this)
  have e₂ : twistMap h₂.isSmooth b₀ b₂ n γ = 0 := by
    rw [hγ, twistMap_sub, twistMap_comp, twistMap_comp, h₂.twistMap_chern c h',
      h₂.twistMap_chern c h, Ext.comp_zero, Ext.zero_comp, sub_self]
  have e₁ : twistMap h₁.isSmooth b₀ b₂ n γ = 0 := by
    rw [hγ, twistMap_sub, twistMap_comp, twistMap_comp, h₁.twistMap_chern c h',
      h₁.twistMap_chern c h, Ext.comp_zero, Ext.zero_comp, sub_self]
  have e₃ : twistMap h₃.isSmooth b₀ b₂ n γ = 0 := by
    rw [hγ, twistMap_sub, twistMap_comp, twistMap_comp, twistMap_chern_one, twistMap_chern_one,
      twistMap_chern_one, twistMap_chern_one, hδ, sub_self]
  obtain ⟨y, hy⟩ := (h₂.twistMap_eq_zero_iff c h' hn γ).1 e₂
  have hy' : twistMap h₁.isSmooth b₀ b₁ 2 y = 0 := by
    refine i₁ _ ?_
    rwa [← hy, twistMap_comp, twistMap_chern_one] at e₁
  obtain ⟨s, rfl⟩ := (h₁.twistMap_eq_zero_iff c h (zero_add 2) y).1 hy'
  rw [← hy, twistMap_comp, twistMap_comp, twistMap_chern_one, twistMap_chern_one, hδ] at e₃
  rw [← hy, h₃.eq_zero_of_twistMap c (i₃ _ _ h _ _ _ _ (i₃ _ _ h' _ _ _ _ e₃)), Ext.zero_comp,
    Ext.zero_comp]

theorem chern_mul_of_isPuncture {b b' : ℤ} (h : b + 1 = b')
    (i₁ : ∀ y : Ext (C := Sheaf (etaleTopology U₁ F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b) 0, y.comp (c.chern (χ₂.pullback σ₁) h) (zero_add 2) = 0 → y = 0)
    (q₁ : (χ₁ * χ₂).pullback σ₁ = χ₂.pullback σ₁) (q₂ : (χ₁ * χ₂).pullback σ₂ = χ₁.pullback σ₂) :
    c.chern (χ₁ * χ₂) h = c.chern χ₁ h + c.chern χ₂ h := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = c.chern (χ₁ * χ₂) h - (c.chern χ₁ h + c.chern χ₂ h) := ⟨_, rfl⟩
  suffices γ = 0 from sub_eq_zero.1 (hγ.symm.trans this)
  have e₂ : twistMap h₂.isSmooth b b' 2 γ = 0 := by
    rw [hγ, twistMap_sub, map_add, h₂.twistMap_chern c h, twistMap_chern_one, twistMap_chern_one,
      q₂, add_zero, sub_self]
  have e₁ : twistMap h₁.isSmooth b b' 2 γ = 0 := by
    rw [hγ, twistMap_sub, map_add, h₁.twistMap_chern c h, twistMap_chern_one, twistMap_chern_one,
      q₁, zero_add, sub_self]
  obtain ⟨s, hs⟩ := (h₂.twistMap_eq_zero_iff c h (zero_add 2) γ).1 e₂
  rw [← hs, twistMap_comp, twistMap_chern_one] at e₁
  rw [← hs, h₁.eq_zero_of_twistMap c (i₁ _ e₁), Ext.zero_comp]

end Universal

variable (S)

theorem gerbe.chern_comp_chern {b₀ b₁ b₂ : ℤ} (h : b₀ + 1 = b₁) (h' : b₁ + 1 = b₂) {n : ℕ}
    (hn : 2 + 2 = n) :
    (c.chern (fst S) h).comp (c.chern (character S.gerbe) h') hn =
      (c.chern (character S.gerbe) h).comp (c.chern (fst S) h') hn :=
  chern_comp_chern_of_isPuncture c (isPuncture_fst S) (isPuncture_splitting_one S.gerbe)
    (isPuncture_diagonal S) rfl h h' hn
    (gerbe.eq_zero_of_comp_character c (constantIso F (isSmooth_projection S) ℓ b₀) h' hn)
    fun _ _ hb _ _ hm ↦
      gerbe.eq_zero_of_comp_character c (constantIso F (isSmooth_projection S) ℓ b₀) hb hm

theorem gerbe.chern_mul {b b' : ℤ} (h : b + 1 = b') :
    c.chern (fst S * character S.gerbe) h = c.chern (fst S) h + c.chern (character S.gerbe) h :=
  chern_mul_of_isPuncture c (isPuncture_fst S) (isPuncture_splitting_one S.gerbe) h
    (gerbe.eq_zero_of_comp_character c (constantIso F (isSmooth_projection S) ℓ b) h (zero_add 2))
    (Character.ext fun _ _ _ _ ↦ one_mul _) (Character.ext fun _ _ _ _ ↦ mul_one _)

end Gerbe

namespace ChernClasses

open gerbe

/-- The Chern class of a product of characters. -/
theorem chern_mul (χ χ' : Character S) {b b' : ℤ} (h : b + 1 = b') :
    c.chern (χ * χ') h = c.chern χ h + c.chern χ' h := by
  let φ := (splitting (χ'.pullback (projection S))).comp (splitting χ)
  have h₁ : (fst S).pullback φ = χ := rfl
  have h₂ : (character S.gerbe).pullback φ = χ' := rfl
  have h₃ : (fst S * character S.gerbe).pullback φ = χ * χ' := rfl
  have := congrArg (twistMap (isSmooth_splitting_comp χ χ') b b' 2) (gerbe.chern_mul c S h)
  rwa [map_add, twistMap_chern_one, twistMap_chern_one, twistMap_chern_one, h₁, h₂, h₃] at this

/-- Products of Chern classes commute. -/
theorem chern_comp_chern (χ χ' : Character S) {b₀ b₁ b₂ : ℤ} (h : b₀ + 1 = b₁) (h' : b₁ + 1 = b₂)
    {n : ℕ} (hn : 2 + 2 = n) :
    (c.chern χ h).comp (c.chern χ' h') hn = (c.chern χ' h).comp (c.chern χ h') hn := by
  let φ := (splitting (χ'.pullback (projection S))).comp (splitting χ)
  have h₁ : (fst S).pullback φ = χ := rfl
  have h₂ : (character S.gerbe).pullback φ = χ' := rfl
  have := congrArg (twistMap (isSmooth_splitting_comp χ χ') b₀ b₂ n)
    (gerbe.chern_comp_chern c S h h' hn)
  rwa [twistMap_comp, twistMap_comp, twistMap_chern_one, twistMap_chern_one, twistMap_chern_one,
    twistMap_chern_one, h₁, h₂] at this

end ChernClasses

end WebsterWilliamson.QuotientStack
