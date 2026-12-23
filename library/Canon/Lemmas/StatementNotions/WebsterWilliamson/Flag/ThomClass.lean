import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.LineSumMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.EulerClass
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LocusClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusExtensions

/-!
# The Thom class of a sum of line bundles

The Thom class of a sum of line bundles is a class of the constant sheaf on the zero section. Its
restriction is the Euler class. If the characters are twisted by the new character of a trivial
gerbe, then it is the only class with this restriction. The other Thom classes are inverse images of
these.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.thom`: the Thom class.
* `WebsterWilliamson.QuotientStack.ChernClasses.Commutes`: classes of the constant sheaf on a closed
  substack that commute with the Chern class of a character.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.comp_thom`: its restriction is the Euler class.
* `WebsterWilliamson.QuotientStack.ChernClasses.locusTwistMap_thom`: inverse images.
* `WebsterWilliamson.QuotientStack.ChernClasses.commutes_thom`: it commutes with the Chern classes
  of characters.
-/

universe w

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {n : ℕ}

/-- The extensions of the constant sheaf by the constant sheaf on a closed substack. -/
theorem bijective_comp_constantRestriction (Z : Set (SemiInvariant S)) (b a : ℤ) (m : ℕ) :
    Function.Bijective fun x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantSheaf F ℓ Z b) (constantSheaf F ℓ Z a) m ↦
        (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) b)).comp x (zero_add m) :=
  bijective_comp_locallyConstantRestriction _ _ _ _ m

variable (C : ChernClasses.{w} k F ℓ)

section Commutes

variable {Z : Set (SemiInvariant S)} {b b' a a' : ℤ} {d : ℕ}

/-- Two classes of the constant sheaf on a closed substack, for different twists, commute with the
Chern class of a character. -/
def ChernClasses.Commutes (ψ : Character S)
    (τ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
      (constantSheaf F ℓ ∅ b') d)
    (σ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z a)
      (constantSheaf F ℓ ∅ a') d) : Prop :=
  ∀ (ha : b + 1 = a) (ha' : b' + 1 = a') (m : ℕ) (hm : 2 + d = m) (hm' : d + 2 = m)
    (γ : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Z b)
      (constantSheaf F ℓ Z a) 2),
    (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) b)).comp γ (zero_add 2) =
      (C.chern ψ ha).comp (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Z) a)) (add_zero 2) →
        γ.comp σ hm = τ.comp (C.chern ψ ha') hm'

variable {C} {φ : Map S T} (hφ : φ.IsSmooth) {Y : Set (SemiInvariant T)} (hY : φ.IsPreimage Y Z)

/-- Inverse images of commuting classes commute. -/
theorem ChernClasses.Commutes.locusTwistMap {ψ : Character T}
    {τ : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Y b)
      (constantSheaf F ℓ ∅ b') d}
    {σ : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ Y a)
      (constantSheaf F ℓ ∅ a') d} (h : C.Commutes ψ τ σ) :
    C.Commutes (ψ.pullback φ) (locusTwistMap hφ hY (.empty φ) b b' d τ)
      (locusTwistMap hφ hY (.empty φ) a a' d σ) := by
  intro ha ha' m hm hm' γ hγ
  obtain ⟨γ', hγ'⟩ := (bijective_comp_constantRestriction (F := F) Y b a 2).2
    ((C.chern ψ ha).comp (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset Y) a)) (add_zero 2))
  have h₁ : QuotientStack.locusTwistMap hφ hY hY b a 2 γ' = γ := by
    refine (bijective_comp_constantRestriction Z b a 2).1 (.trans ?_ hγ.symm)
    have h₂ := congrArg (QuotientStack.locusTwistMap hφ (.empty φ) hY b a 2) hγ'
    rw [locusTwistMap_comp hφ (.empty φ) hY hY, locusTwistMap_comp hφ (.empty φ) (.empty φ) hY,
      locusTwistMap_constantRestriction hφ (.empty φ) hY (Set.empty_subset _) (Set.empty_subset _),
      locusTwistMap_constantRestriction hφ (.empty φ) hY (Set.empty_subset _) (Set.empty_subset _),
      ← twistMap_eq_locusTwistMap hφ, twistMap_chern_one] at h₂
    exact h₂
  have h₂ := congrArg (QuotientStack.locusTwistMap hφ hY (.empty φ) b a' m)
    (h ha ha' m hm hm' γ' hγ')
  rwa [locusTwistMap_comp hφ hY hY (.empty φ), locusTwistMap_comp hφ hY (.empty φ) (.empty φ), h₁,
    ← twistMap_eq_locusTwistMap hφ, twistMap_chern_one] at h₂

end Commutes

variable [IsAlgClosed F]

namespace lineSum

variable {χ : Fin n → Character S} {b : ℤ} (hχ : ∀ (i : Fin n) {a a' : ℤ} (ha : a + 1 = a') {m : ℕ}
    (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ a) m), y.comp (C.chern (χ i) ha) rfl = 0 → y = 0)

include hχ

/-- If the products with the Chern classes are injective, then the classes on the zero section are
the multiples of the Euler class. -/
theorem injective_comp_and {b' : ℤ} {m : ℕ} :
    (Function.Injective fun z : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantSheaf F ℓ (Set.range (coordinate χ)) b) (constantSheaf F ℓ ∅ b') m ↦
        (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp z (zero_add m)) ∧
      ∀ x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
        (constantSheaf F ℓ ∅ b') m, x ∈ C.multiples (constantSheaf F ℓ ∅ b) χ b' m →
          ∃ z : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
            (constantSheaf F ℓ (Set.range (coordinate χ)) b) (constantSheaf F ℓ ∅ b') m,
              (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp z (zero_add m) =
                twistMap (isAffineBundle_projection χ).isSmooth b b' m x := by
  obtain ⟨Z, t, ht, h⟩ := exists_thomQuotient C (constantSheaf F ℓ ∅ b) χ hχ
    (isAffineBundle_projection χ).isSmooth rfl
  let r := constantRestriction F ℓ (Set.empty_subset (Set.range (coordinate χ))) b
  let ι := constantIso F (isAffineBundle_projection χ).isSmooth ℓ b
  obtain ⟨e, he⟩ := ht.exists_iso (.iso_comp ι.hom (isOpenQuotient_constantRestriction χ b))
  have he : t ≫ e.hom = ι.hom ≫ r := he
  constructor
  · intro y z hyz
    have hyz : (Ext.mk₀ r).comp y (zero_add m) = (Ext.mk₀ r).comp z (zero_add m) := hyz
    have h₁ : (Ext.mk₀ t).comp ((Ext.mk₀ e.hom).comp y (zero_add m)) (zero_add m) =
        (Ext.mk₀ t).comp ((Ext.mk₀ e.hom).comp z (zero_add m)) (zero_add m) := by
      rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, he, ← Ext.mk₀_comp_mk₀_assoc, hyz,
        Ext.mk₀_comp_mk₀_assoc]
    rw [← Ext.mk₀_id_comp y, ← Ext.mk₀_id_comp z, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀_assoc,
      (h b' m).1 h₁, Ext.mk₀_comp_mk₀_assoc]
  · intro x hx
    obtain ⟨z, hz⟩ := ((h b' m).2 x).2 hx
    refine ⟨(Ext.mk₀ e.inv).comp z (zero_add m), ?_⟩
    have h₁ : r ≫ e.inv = ι.inv ≫ t := by
      rw [Iso.comp_inv_eq, Category.assoc, he, ι.inv_hom_id_assoc]
    change (Ext.mk₀ r).comp _ _ = _
    rw [Ext.mk₀_comp_mk₀_assoc, h₁, ← Ext.mk₀_comp_mk₀_assoc, hz, extMap_apply]
    simp [twistMap, extMap_apply, ι]

end lineSum

omit [Fintype k] in
theorem gerbe.isSmooth_map {φ : Map S T} (hφ : φ.IsSmooth) : (gerbe.map φ).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  obtain ⟨g, u⟩ : T.Group (B ⧸ I) × (B ⧸ I)ˣ := g
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hφ (gerbe.isSmooth_projection S hx) B I hI y f g hg
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective u.1
  have hb' : IsUnit b := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 (hb ▸ u.isUnit)
  exact ⟨f', ((g', hb'.unit) : T.Group B × Bˣ), h₁, Prod.ext h₂ (Units.ext hb), h₃⟩

omit [Fintype k] in
/-- The zeros of the coordinates. -/
theorem lineSum.isPreimage_map {ι : Type} {φ : Map S T} {χ : ι → Character S}
    {χ' : ι → Character T} (h : ∀ i, (χ' i).pullback φ = χ i) :
    (map φ h).IsPreimage (Set.range (coordinate χ')) (Set.range (coordinate χ)) :=
  fun A _ _ x I ↦ by simp only [Set.forall_mem_range]; rfl

namespace ChernClasses

open lineSum

theorem eq_zero_of_comp_chern_twist (χ : Character S) {a b b' : ℤ} (hb : b + 1 = b') {m : ℕ}
    (y : Ext (C := Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ a)
      (constantSheaf F ℓ ∅ b) m) (hy : y.comp (C.chern (gerbe.twist χ) hb) rfl = 0) : y = 0 :=
  gerbe.eq_zero_of_comp_chern C χ⁻¹ (constantIso F (gerbe.isSmooth_projection S) ℓ a) hb rfl y hy

variable (χ : Fin n → Character S) {b b' : ℤ} (h : b + n = b')

include C in
/-- On the sum of line bundles that are twisted by the new character of a trivial gerbe, a class on
the zero section is determined by its restriction. -/
theorem injective_comp_twist (b b' : ℤ) (m : ℕ) :
    Function.Injective fun z : Ext (C := Sheaf (etaleTopology (lineSum (gerbe.twist ∘ χ)) F)
      (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ (Set.range (coordinate (gerbe.twist ∘ χ))) b)
        (constantSheaf F ℓ ∅ b') m ↦
          (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp z (zero_add m) :=
  (injective_comp_and C (χ := gerbe.twist ∘ χ)
    fun i _ _ ha _ y ↦ C.eq_zero_of_comp_chern_twist (χ i) ha y).1

theorem exists_comp_eq_euler : ∃ τ : Ext (C := Sheaf (etaleTopology (lineSum (gerbe.twist ∘ χ)) F)
      (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ (Set.range (coordinate (gerbe.twist ∘ χ))) b)
        (constantSheaf F ℓ ∅ b') (2 * n),
    (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp τ (zero_add _) =
      C.euler (fun i ↦ (gerbe.twist (χ i)).pullback (projection (gerbe.twist ∘ χ))) h := by
  obtain ⟨τ, hτ⟩ := (injective_comp_and C (χ := gerbe.twist ∘ χ)
    fun i _ _ ha _ y ↦ C.eq_zero_of_comp_chern_twist (χ i) ha y).2 _
      (C.euler_mem_multiples (gerbe.twist ∘ χ) h)
  exact ⟨τ, hτ.trans (C.twistMap_euler h @(isAffineBundle_projection _).isSmooth _)⟩

/-- The Thom class of a sum of line bundles that are twisted by the new character of a trivial
gerbe. -/
def twistedThom : Ext (C := Sheaf (etaleTopology (lineSum (gerbe.twist ∘ χ)) F)
      (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ (Set.range (coordinate (gerbe.twist ∘ χ))) b)
        (constantSheaf F ℓ ∅ b') (2 * n) :=
  (C.exists_comp_eq_euler χ h).choose

theorem comp_twistedThom :
    (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp (C.twistedThom χ h)
      (zero_add _) = C.euler (fun i ↦ (gerbe.twist (χ i)).pullback (projection (gerbe.twist ∘ χ)))
        h :=
  (C.exists_comp_eq_euler χ h).choose_spec

omit [Fintype k] in
theorem isSmooth_splitting : (lineSum.map (χ' := gerbe.twist ∘ χ)
    (gerbe.splitting (1 : Character S)) fun i ↦ gerbe.twist_pullback_splitting (χ i)).IsSmooth :=
  isSmooth_map _ _ (gerbe.isPuncture_splitting 1).isSmooth

/-- The Thom class of a sum of line bundles. -/
def thom : Ext (C := Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ (Set.range (coordinate χ)) b) (constantSheaf F ℓ ∅ b') (2 * n) :=
  locusTwistMap (isSmooth_splitting χ) (isPreimage_map _) (.empty _) b b' (2 * n)
    (C.twistedThom χ h)

/-- The restriction of the Thom class is the Euler class. -/
theorem comp_thom :
    (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp (C.thom χ h) (zero_add _) =
      C.euler (fun i ↦ (χ i).pullback (projection χ)) h := by
  refine (comp_locusTwistMap (isSmooth_splitting χ) (isPreimage_map _) _).trans ?_
  rw [comp_twistedThom, twistMap_euler]
  exact congrArg (C.euler · h) (funext fun i ↦ congrArg (Character.pullback · (projection χ))
    (gerbe.twist_pullback_splitting (χ i)))

/-- The inverse image of the Thom class. -/
theorem locusTwistMap_thom {φ : Map S T} (hφ : φ.IsSmooth) {χ' : Fin n → Character T}
    (hχ : ∀ i, (χ' i).pullback φ = χ i) :
    locusTwistMap (isSmooth_map φ hχ hφ) (isPreimage_map hχ) (.empty _) b b' (2 * n)
      (C.thom χ' h) = C.thom χ h := by
  have hχ' (i : Fin n) : ((gerbe.twist ∘ χ') i).pullback (gerbe.map φ) = (gerbe.twist ∘ χ) i :=
    (gerbe.twist_pullback_map φ (χ' i)).trans (congrArg gerbe.twist (hχ i))
  have hφ' : (lineSum.map (gerbe.map φ) hχ').IsSmooth := isSmooth_map _ _ (gerbe.isSmooth_map hφ)
  have key : locusTwistMap hφ' (isPreimage_map hχ') (.empty _) b b' (2 * n) (C.twistedThom χ' h) =
      C.twistedThom χ h := by
    refine C.injective_comp_twist χ b b' (2 * n) ((comp_locusTwistMap hφ' (isPreimage_map hχ')
      _).trans ?_)
    rw [comp_twistedThom, twistMap_euler]
    refine Eq.trans ?_ (C.comp_twistedThom χ h).symm
    exact congrArg (C.euler · h) (funext fun i ↦ congrArg (Character.pullback · (projection _))
      (hχ' i))
  let σ := lineSum.map (χ' := gerbe.twist ∘ χ') (gerbe.splitting (1 : Character T))
    fun i ↦ gerbe.twist_pullback_splitting (χ' i)
  have hψ : (σ.comp (lineSum.map φ hχ)).IsPreimage (Set.range (coordinate (gerbe.twist ∘ χ')))
    (Set.range (coordinate χ)) := (isPreimage_map _).comp (isPreimage_map hχ)
  have h₁ := locusTwistMap_locusTwistMap (isSmooth_map φ hχ hφ) (isSmooth_splitting χ')
    (isPreimage_map _) (.empty _) (isPreimage_map hχ) (.empty _)
      ((isSmooth_splitting χ').comp (isSmooth_map φ hχ hφ)) rfl hψ (.empty _) (C.twistedThom χ' h)
  have h₂ := locusTwistMap_locusTwistMap (isSmooth_splitting χ) hφ' (isPreimage_map hχ') (.empty _)
    (isPreimage_map _) (.empty _) ((isSmooth_splitting χ').comp (isSmooth_map φ hχ hφ)) rfl hψ
      (.empty _) (C.twistedThom χ' h)
  exact h₁.trans (h₂.symm.trans (congrArg _ key))

/-- The Thom class commutes with the Chern classes of characters. -/
theorem commutes_thom (ψ : Character S) {a a' : ℤ} (h' : a + n = a') :
    C.Commutes (ψ.pullback (projection χ)) (C.thom χ h) (C.thom χ h') := by
  let ψ' := (ψ.pullback (gerbe.projection S)).pullback (projection (gerbe.twist ∘ χ))
  refine Commutes.locusTwistMap (ψ := ψ') (isSmooth_splitting χ) (isPreimage_map _) ?_
  intro ha ha' m hm hm' γ hγ
  refine C.injective_comp_twist χ b a' m ((Ext.comp_assoc _ _ _ (zero_add 2) hm (by lia)).symm.trans
    ((congrArg (Ext.comp · _ hm) hγ).trans ((Ext.comp_assoc_of_second_deg_zero ..).trans ?_)))
  exact ((congrArg (Ext.comp _ · hm) (C.comp_twistedThom χ h')).trans
    (C.chern_comp_euler _ h ψ' ha ha' h' hm)).trans ((congrArg (Ext.comp · _ _)
      (C.comp_twistedThom χ h).symm).trans (Ext.comp_assoc _ _ _ (zero_add _) _ (by lia)))

end ChernClasses

end WebsterWilliamson.QuotientStack
