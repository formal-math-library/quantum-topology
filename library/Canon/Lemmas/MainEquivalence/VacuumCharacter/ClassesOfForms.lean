import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterNatural
import Canon.Lemmas.MainEquivalence.VacuumCharacter.LinearForms

/-!
# Classes of points of `Bun_N` from a linear form

Let the torus bundle `F` have sections on two affine charts that meet in a third. A linear form on
the functions on the overlap that vanishes exactly on the Čech differences of the line of a root is
a functional on the sections of this line. A section with value `1` is a cocycle, and the crossed
functions of a point of `Bun_N` on the two charts differ by a multiple of it, natural in the point.

## Main results

* `LanglandsStatement.exists_functional_of_linearForm`: the functional of a linear form.
* `LanglandsStatement.exists_hasClass_of_functional`: the classes of the points.
* `LanglandsStatement.HasClass.smul`: the class for a multiple of the cocycle.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent
open BunUnipotent.Cospan
open AlgebraicGeometry.Scheme.Modules (sectionRes)

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X}

/-- Dividing the cocycle by a number multiplies the class by it. -/
theorem HasClass.smul {α : Λ} {ξ a : H ⧸ P.borel} {U₀ U₁ : X.left.Opens}
    {c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)} {A : BunUnipotentPoint P X F}
    {s : A.borel.algebra} (h : HasClass ξ a U₀ U₁ c A s) {b : k} (hb : b ≠ 0) :
    HasClass ξ a U₀ U₁ ((show Γ(X.left, U₀ ⊓ U₁) from
      algebraMap k (overSections X.hom (U₀ ⊓ U₁)) b⁻¹) • c) A (b • s) := by
  obtain ⟨f₀, f₁, h₀, h₁, h⟩ := h
  refine ⟨f₀, f₁, h₀, h₁, h.trans ?_⟩
  rw [lineFunction_smul, toTotal_algebraMap, map_mul, map_smul, AlgHom.commutes,
    ← Algebra.smul_def, smul_mul_smul_comm, mul_inv_cancel₀ hb, one_smul]

section Functional

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {α : Λ} {a : H ⧸ P.borel}
  (ha : Coalgebra.comul (R := k) a = r (AddMonoidAlgebra.single α 1) ⊗ₜ[k] a + a ⊗ₜ[k] 1)
  {U₀ U₁ : X.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
  (h₀₁ : IsAffineOpen (U₀ ⊓ U₁)) {σ₀ : openOver U₀ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀)
  {σ₁ : openOver U₁ ⟶ F.tot} (hσ₁ : σ₁ ≫ F.proj = openι U₁)
  {ℓ' : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) →+ k}
  (hsmul : ∀ (b : k) x, ℓ' ((show Γ(X.left, U₀ ⊓ U₁) from
    algebraMap k (overSections X.hom (U₀ ⊓ U₁)) b) • x) = b * ℓ' x)
  (hsurj : Function.Surjective ℓ')
  (hker' : ∀ x, ℓ' x = 0 ↔ ∃ p q, sectionRes _ inf_le_left p - sectionRes _ inf_le_right q = x)

include hH hr ha h₀ h₁ h₀₁ hσ₀ hσ₁ hsmul hsurj hker' in
/-- **The classes of the points of `Bun_N`** at a root whose line has a one-dimensional first
cohomology. -/
theorem exists_hasClass_of_functional :
    ∃ c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁), ℓ' c = 1 ∧
      ∃ s : ∀ A : BunUnipotentPoint P X F, A.borel.algebra,
        (∀ A, HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ c A (s A)) ∧
          ∀ ⦃A A' : BunUnipotentPoint P X F⦄ (m : A ⟶ A'), m.borel.map.hom (s A) = s A' := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨g₀, hg₀, -⟩ := SplitTorus.existsUnique_translation_section F _ hσ₀
  obtain ⟨g₁, hg₁, -⟩ := SplitTorus.existsUnique_translation_section F _ hσ₁
  let L := F.associatedBundle (FDComod.character k α)
  let e₀ : Γ(L, U₀) := ⟨_, SplitTorus.frameFun_tmul_mem F hσ₀ hg₀ α⟩
  let e₁ : Γ(L, U₁) := ⟨_, SplitTorus.frameFun_tmul_mem F hσ₁ hg₁ α⟩
  have ht₀' : L.IsTrivializingSection e₀ := SplitTorus.isTrivializingSection_frame F hσ₀ hg₀ α
  have ht₁' : L.IsTrivializingSection e₁ := SplitTorus.isTrivializingSection_frame F hσ₁ hg₁ α
  have he₀ : IsUnit (lineFunction e₀) := by
    rw [lineFunction_eq (a := SplitTorus.frameFun F g₀ (-α)) rfl]
    exact IsUnit.of_mul_eq_one (SplitTorus.frameFun F g₀ α)
      ((mul_comm _ _).trans (SplitTorus.charFun_mul_neg g₀ α))
  have he₁ : IsUnit (lineFunction e₁) := by
    rw [lineFunction_eq (a := SplitTorus.frameFun F g₁ (-α)) rfl]
    exact IsUnit.of_mul_eq_one (SplitTorus.frameFun F g₁ α)
      ((mul_comm _ _).trans (SplitTorus.charFun_mul_neg g₁ α))
  let res₀ := sectionRes L (inf_le_left : U₀ ⊓ U₁ ≤ U₀)
  let res₁ := sectionRes L (inf_le_right : U₀ ⊓ U₁ ≤ U₁)
  obtain ⟨v, hv⟩ := (ht₀' (U₀ ⊓ U₁) inf_le_left).2 (res₁ e₁)
  let ℓ : overSections X.hom (U₀ ⊓ U₁) →ₗ[k] k :=
    { toFun := fun o => ℓ' ((show Γ(X.left, U₀ ⊓ U₁) from o) • res₀ e₀)
      map_add' := fun o o' => (congrArg ℓ' (add_smul (R := Γ(X.left, U₀ ⊓ U₁)) _ _ _)).trans
        (map_add ℓ' _ _)
      map_smul' := fun b o => by
        rw [Algebra.smul_def]
        exact (congrArg ℓ' (mul_smul (α := Γ(X.left, U₀ ⊓ U₁)) _ _ _)).trans (hsmul b _) }
  have hframe : ∀ x : Γ(L, U₀ ⊓ U₁), ∃ o : Γ(X.left, U₀ ⊓ U₁), o • res₀ e₀ = x :=
    (ht₀' (U₀ ⊓ U₁) inf_le_left).2
  have hres : ∀ {V : X.left.Opens} (h : U₀ ⊓ U₁ ≤ V) (o : overSections X.hom V) (e : Γ(L, V)),
      sectionRes L h ((show Γ(X.left, V) from o) • e) =
        (show Γ(X.left, U₀ ⊓ U₁) from curveRes h o) • sectionRes L h e := fun h o e =>
    (Scheme.Modules.sectionRes_smul L h _ e).trans
      (congrArg (· • sectionRes L h e) (overMap_res h o).symm)
  obtain ⟨x₁, hx₁⟩ := hsurj 1
  obtain ⟨γ, hγx⟩ := hframe x₁
  have hγ : ℓ γ = 1 := (congrArg ℓ' hγx).trans hx₁
  have hℓ₀ : ∀ o, ℓ (curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o) = 0 := fun o =>
    (hker' _).2 ⟨(show Γ(X.left, U₀) from o) • e₀, 0, by
      rw [map_zero, sub_zero, hres inf_le_left o e₀]⟩
  have hℓ₁ : ∀ o, ℓ ((show overSections X.hom (U₀ ⊓ U₁) from v) *
      curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o) = 0 := fun o => by
    refine (hker' _).2 ⟨0, -((show Γ(X.left, U₁) from o) • e₁), ?_⟩
    rw [map_zero, map_neg, zero_sub, neg_neg, hres inf_le_right o e₁]
    refine (congrArg (_ • ·) hv.symm).trans ?_
    exact (smul_smul (α := L.presheaf.obj (op (U₀ ⊓ U₁))) _ _ _).trans
      (congrArg (· • res₀ e₀) (mul_comm _ _))
  have hkerℓ : ∀ o, ℓ o = 0 → ∃ o₀ o₁, o = curveRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) o₀ -
      (show overSections X.hom (U₀ ⊓ U₁) from v) *
        curveRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) o₁ := fun o ho => by
    obtain ⟨p, q, hpq⟩ := (hker' _).1 ho
    obtain ⟨o₀, ho₀⟩ := (ht₀' U₀ le_rfl).2 p
    obtain ⟨o₁, ho₁⟩ := (ht₁' U₁ le_rfl).2 q
    refine ⟨o₀, o₁, (ht₀' (U₀ ⊓ U₁) inf_le_left).1 ?_⟩
    refine Eq.trans ?_ (sub_smul (R := Γ(X.left, U₀ ⊓ U₁)) _ _ _).symm
    refine hpq.symm.trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (congrArg res₀ (ho₀.symm.trans (congrArg (o₀ • ·)
        (Scheme.Modules.sectionRes_self L e₀)))).trans (hres inf_le_left o₀ e₀)
    · refine (congrArg res₁ (ho₁.symm.trans (congrArg (o₁ • ·)
        (Scheme.Modules.sectionRes_self L e₁)))).trans ((hres inf_le_right o₁ e₁).trans ?_)
      refine (congrArg (_ • ·) hv.symm).trans ?_
      exact (smul_smul (α := L.presheaf.obj (op (U₀ ⊓ U₁))) _ _ _).trans
        (congrArg (· • res₀ e₀) (mul_comm _ _))
  have heu : res₁ e₁ = v • res₀ e₀ := hv.symm
  have hex (A : BunUnipotentPoint P X F) :
      ∃ s, HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ (γ • res₀ e₀) A s :=
    exists_hasClass _ heu he₀ hγ A hinj hr hA ha h₀ h₁ h₀₁ _ hσ₀ _ hσ₁ hkerℓ rfl
  choose s hs using hex
  exact ⟨γ • res₀ e₀, hγ, s, hs, fun A A' m => HasClass.unique _ heu he₀ he₁ hγ A' hinj hr h₀ h₁ h₀₁
    hℓ₀ hℓ₁ rfl ((hs A).map m) (hs A')⟩

end Functional

section Charts

variable {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁) {α : Λ} {l : R →ₗ[k] k} (hl₀ : l ≠ 0)
  (hl : ∀ z, l z = 0 ↔ ∃ o₀ o₁, z = a₀ o₀ - c.point (Multiplicative.ofAdd α) * a₁ o₁)
  {U₀ U₁ : X.left.Opens} (h₀ : (U₀ : Set X.left) = Set.range c.chart₀.left)
  (h₁ : (U₁ : Set X.left) = Set.range c.chart₁.left)

include hl₀ hl h₀ h₁ in
/-- A linear form on the overlap of two charts as a functional on the sections of a line. -/
theorem exists_functional_of_linearForm :
    ∃ ℓ' : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) →+ k,
      (∀ (b : k) x, ℓ' ((show Γ(X.left, U₀ ⊓ U₁) from
        algebraMap k (overSections X.hom (U₀ ⊓ U₁)) b) • x) = b * ℓ' x) ∧ Function.Surjective ℓ' ∧
      ∀ x, ℓ' x = 0 ↔ ∃ p q, sectionRes _ inf_le_left p - sectionRes _ inf_le_right q = x := by
  have := c.isOpenPair.left
  have := c.isOpenPair.right
  have hi₀ : ⊤ ≤ c.chart₀.left ⁻¹ᵁ U₀ := fun p _ ↦ (Set.ext_iff.1 h₀ _).2 ⟨p, rfl⟩
  have hi₁ : ⊤ ≤ c.chart₁.left ⁻¹ᵁ U₁ := fun p _ ↦ (Set.ext_iff.1 h₁ _).2 ⟨p, rfl⟩
  have hj₀ : U₀ ≤ c.chart₀.left.opensRange := fun p hp ↦ (Set.ext_iff.1 h₀ p).1 hp
  have hj₁ : U₁ ≤ c.chart₁.left.opensRange := fun p hp ↦ (Set.ext_iff.1 h₁ p).1 hp
  have hw : affineMap a₀ ≫ c.chart₀ = affineMap a₁ ≫ c.chart₁ := c.isPullback.w
  let t : affineBase R ⟶ F.tot := affineMap a₀ ≫ c.sect₀
  let t₁ : affineBase R ⟶ F.tot := affineMap a₁ ≫ c.sect₁
  have ht : t ≫ F.proj = affineMap a₀ ≫ c.chart₀ := by rw [Category.assoc, c.sect₀_proj]
  have ht₁ : t₁ ≫ F.proj = affineMap a₀ ≫ c.chart₀ := by rw [Category.assoc, c.sect₁_proj, hw]
  have hp := c.isPullback.map (Over.forget _)
  have : IsOpenImmersion (affineMap a₀).left :=
    MorphismProperty.of_isPullback hp.flip ‹IsOpenImmersion c.chart₁.left›
  have : IsOpenImmersion (affineMap a₀ ≫ c.chart₀).left :=
    inferInstanceAs (IsOpenImmersion ((affineMap a₀).left ≫ c.chart₀.left))
  have hV : ⊤ ≤ (affineMap a₀ ≫ c.chart₀).left ⁻¹ᵁ (U₀ ⊓ U₁) := fun p _ ↦
    ⟨(Set.ext_iff.1 h₀ _).2 ⟨_, rfl⟩,
      (Set.ext_iff.1 h₁ _).2 ⟨_, (congrArg (fun z ↦ z.left p) hw).symm⟩⟩
  have hV' : U₀ ⊓ U₁ ≤ (affineMap a₀ ≫ c.chart₀).left.opensRange := by
    rintro z ⟨hz₀, hz₁⟩
    obtain ⟨x₀, rfl⟩ := (Set.ext_iff.1 h₀ z).1 hz₀
    obtain ⟨x₁, hx⟩ := (Set.ext_iff.1 h₁ _).1 hz₁
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x₀ x₁ hx.symm
    refine ⟨hp.isoPullback.inv z, ?_⟩
    have := congrArg (fun f ↦ f z) hp.isoPullback_inv_fst
    exact congrArg c.chart₀.left (this.trans hz)
  have k₀ : ⊤ ≤ c.sect₀.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₀) := le_preimage_proj c.sect₀_proj hi₀
  have k₁ : ⊤ ≤ c.sect₁.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) := le_preimage_proj c.sect₁_proj hi₁
  have hv := bijective_pointValue_lineFunction ht hV hV' α
  have hv₀ := bijective_pointValue_lineFunction c.sect₀_proj hi₀ hj₀ α
  have hv₁ := bijective_pointValue_lineFunction c.sect₁_proj hi₁ hj₁ α
  have hT : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ (U₀ ⊓ U₁)) := le_preimage_proj ht hV
  have hd (p : Γ(F.associatedBundle (FDComod.character k α), U₀))
      (q : Γ(F.associatedBundle (FDComod.character k α), U₁)) :
      F.pointValue t hT (lineFunction
        (sectionRes _ (inf_le_left : U₀ ⊓ U₁ ≤ U₀) p - sectionRes _ inf_le_right q)) =
        a₀ (F.pointValue c.sect₀ k₀ (lineFunction p)) - c.point (Multiplicative.ofAdd α) *
          a₁ (F.pointValue c.sect₁ k₁ (lineFunction q)) := by
    have l₀ : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₀) := fun p hp ↦ (hT hp).1
    have l₁ : ⊤ ≤ t.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) := fun p hp ↦ (hT hp).2
    have l₁' : ⊤ ≤ t₁.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U₁) := fun p _ ↦ k₁ trivial
    rw [lineFunction_sub, map_sub, lineFunction_res, lineFunction_res,
      SchemeTorsor.pointValue_totalRes _ hT l₀, SchemeTorsor.pointValue_totalRes _ hT l₁,
      pointValue_lineFunction_act q l₁ c.point c.transition.symm l₁',
      SchemeTorsor.pointValue_affineMap k₀ a₀ rfl l₀,
      SchemeTorsor.pointValue_affineMap k₁ a₁ rfl l₁']
  refine ⟨AddMonoidHom.mk' (fun s => l (F.pointValue t hT (lineFunction s))) fun s s' => ?_,
    fun b x => ?_, fun y => ?_, fun x => ?_⟩
  · rw [lineFunction_add, map_add, map_add]
  · change l (F.pointValue t hT (lineFunction _)) = b * l (F.pointValue t hT (lineFunction x))
    rw [lineFunction_smul, toTotal_algebraMap, map_mul, AlgHom.commutes, ← Algebra.smul_def,
      map_smul, smul_eq_mul]
  · obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 hl₀
    obtain ⟨x, hx⟩ := hv.2 ((y * (l z)⁻¹) • z)
    refine ⟨x, (congrArg l hx).trans ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  · refine (hl _).trans ⟨fun ⟨o₀, o₁, h⟩ => ?_, fun ⟨p, q, h⟩ => ⟨_, _, h ▸ hd p q⟩⟩
    obtain ⟨p, rfl⟩ := hv₀.2 o₀
    obtain ⟨q, rfl⟩ := hv₁.2 o₁
    exact ⟨p, q, hv.1 ((hd p q).trans h.symm)⟩

end Charts

end LanglandsStatement
