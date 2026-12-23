import Canon.Lemmas.MainEquivalence.Reducible.CouniversalSpans
import Canon.Lemmas.MainEquivalence.TensorLinear.CouniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.UniversalPairs

/-!
# New labels keep couniversal arrows

Let a functor of modules commute with the pullback of modules without labels to modules with new
labels, and let it keep the arrows that are couniversal for it, as a square of functors between the
fibres.  Then it does so in the form of arrows: for cocartesian arrows `T ⟶ T₁` and `Q ⟶ Q₁` over
the change of labels, `S T₁ ⟶ Q₁` is couniversal if `S T ⟶ Q` is.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsFibreFunctor`: the objects over one operator.
* `SatakeTheory.MainEquivalence.IsCouniversalOver.of_newLabels`
-/

universe w u

open CategoryTheory Functor SegalAction SSet Simplicial InfinityCat LanglandsTheory
  SatakeTheory.ModuleFibre
open SatakeTheory.CoarseFunctor (KeepsCouniversal KeepsCouniversalArrows)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

section

variable {B C D E 𝒮 𝒴 𝒵 : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  [Category* 𝒮] [Category* 𝒴] [Category* 𝒵] {P : 𝒴 ⥤ 𝒮} {P' : 𝒵 ⥤ 𝒮} {S : 𝒴 ⥤ 𝒵} {s t : 𝒮}

/-- Objects over `s`. -/
abbrev IsFibreFunctor (U : B ⥤ 𝒴) (P : 𝒴 ⥤ 𝒮) (s : 𝒮) : Prop :=
  IsPullbackFunctor U ((Functor.const B).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})) (Functor.fromPUnit s) P

theorem IsFibreFunctor.existsUnique {U : B ⥤ 𝒴} (h : IsFibreFunctor U P s) {x y : B}
    {φ : U.obj x ⟶ U.obj y} (hφ : P.IsHomLift (𝟙 s) φ) : ∃! f, U.map f = φ := by
  obtain ⟨f, ⟨-, hf⟩, hu⟩ := h.existsUnique_hom (𝟙 ⟨⟨⟩⟩) rfl rfl φ hφ
  exact ⟨f, hf, fun f' hf' => hu f' ⟨IsHomLift.map _ f', hf'⟩⟩

theorem IsFibreFunctor.isHomLift {U : B ⥤ 𝒴} (h : IsFibreFunctor U P s) {x y : B} (f : x ⟶ y) :
    P.IsHomLift (𝟙 s) (U.map f) :=
  h.isHomLift_map (𝟙 ⟨⟨⟩⟩) f (IsHomLift.map _ f)

/-- Couniversal arrows of a fibre. -/
theorem isCouniversalOver_iff_bijective {U : B ⥤ 𝒴} {V : D ⥤ 𝒵} (h : IsFibreFunctor U P s)
    (h' : IsFibreFunctor V P' s) {b : B ⥤ D} (e : b ⋙ V = U ⋙ S) {N : B} {N' : D}
    {ν : b.obj N ⟶ N'} {μ : S.obj (U.obj N) ⟶ V.obj N'}
    (hμ : V.map ν = eqToHom (Functor.congr_obj e N) ≫ μ) :
    IsCouniversalOver P P' S s μ ↔ ∀ M, Function.Bijective fun g : M ⟶ N => b.map g ≫ ν := by
  have lift {x y : D} (f : x ⟶ y) : ((Functor.const D).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})).IsHomLift
    (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1})) f := IsHomLift.map _ f
  have lift' {x y : B} (f : x ⟶ y) : ((Functor.const B).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})).IsHomLift
    (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1})) f := IsHomLift.map _ f
  refine (isCouniversalOver_iff h h' (eqToIso e) (o := ⟨⟨⟩⟩) (fun _ => lift _) (fun {x} _ => ?_) rfl
    (lift ν) (hμ.trans (congrArg (· ≫ μ) (eqToHom_app e N).symm))).symm.trans
      ⟨fun H M => ⟨fun g g' hg => ?_, fun g => ?_⟩, fun H M _ g _ => ?_⟩
  · have h₁ := h'.isHomLift (𝟙 (b.obj x))
    rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _ (IsHomLift.domain_eq P' (𝟙 s) (V.map (𝟙 (b.obj x))))
  · exact (H rfl (lift (b.map g' ≫ ν))).unique ⟨lift' _, hg⟩ ⟨lift' _, rfl⟩
  · obtain ⟨f, hf, -⟩ := H rfl (lift g)
    exact ⟨f, hf.2⟩
  · obtain ⟨f, rfl⟩ := (H M).2 g
    exact ⟨f, ⟨lift' _, rfl⟩, fun f' hf' => (H M).1 hf'.2⟩

/-- Cocartesian arrows from one object have isomorphic ends. -/
theorem IsFibreFunctor.exists_iso {U : B ⥤ 𝒴} (h : IsFibreFunctor U P t) {x y : B} {a : 𝒴}
    {r : 𝒮} {f : r ⟶ t} {φ : a ⟶ U.obj x} (hφ : P.IsCocartesian f φ) {ψ : a ⟶ U.obj y}
    (hψ : P.IsCocartesian f ψ) : ∃ i : x ≅ y, φ ≫ U.map i.hom = ψ := by
  obtain ⟨i, hi, -⟩ := h.existsUnique (IsCocartesian.map_isHomLift P f φ ψ)
  obtain ⟨j, hj, -⟩ := h.existsUnique (IsCocartesian.map_isHomLift P f ψ φ)
  refine ⟨⟨i, j, ?_, ?_⟩, by rw [hi, IsCocartesian.fac]⟩
  · refine (h.existsUnique (h.isHomLift (𝟙 x))).unique ?_ rfl
    rw [U.map_comp, hi, hj, U.map_id]
    exact (IsCocartesian.codomainUniqueUpToIso P f φ ψ).hom_inv_id
  · refine (h.existsUnique (h.isHomLift (𝟙 y))).unique ?_ rfl
    rw [U.map_comp, hi, hj, U.map_id]
    exact (IsCocartesian.codomainUniqueUpToIso P f φ ψ).inv_hom_id

/-- **Couniversal arrows after a change of labels.** -/
theorem IsCouniversalOver.of_keepsCouniversal {f : s ⟶ t} {U₀ : B ⥤ 𝒴} {U₁ : C ⥤ 𝒴} {V₀ : D ⥤ 𝒵}
    {V₁ : E ⥤ 𝒵} (h₀ : IsFibreFunctor U₀ P s) (h₁ : IsFibreFunctor U₁ P t)
    (k₀ : IsFibreFunctor V₀ P' s) (k₁ : IsFibreFunctor V₁ P' t) {b : B ⥤ D} {A : C ⥤ E} {p : B ⥤ C}
    {G : D ⥤ E} (e₀ : b ⋙ V₀ = U₀ ⋙ S) (e₁ : A ⋙ V₁ = U₁ ⋙ S)
    (hS : ∀ {x y : 𝒴} {φ : x ⟶ y}, P.IsStronglyCocartesian f φ →
      P'.IsStronglyCocartesian f (S.map φ))
    (σ : U₀ ⟶ p ⋙ U₁) (hσ : ∀ x, P.IsStronglyCocartesian f (σ.app x))
    (τ : V₀ ⟶ G ⋙ V₁) (hτ : ∀ x, P'.IsStronglyCocartesian f (τ.app x))
    (h : KeepsCouniversal p A b G) {T T₁ : 𝒴} {Q Q₁ : 𝒵} {a : T ⟶ T₁}
    (ha : P.IsStronglyCocartesian f a) {c : Q ⟶ Q₁} (hc : P'.IsStronglyCocartesian f c)
    {ν : S.obj T ⟶ Q} (hν : P'.IsHomLift (𝟙 s) ν) {ν₁ : S.obj T₁ ⟶ Q₁}
    (hν₁ : P'.IsHomLift (𝟙 t) ν₁) (hac : S.map a ≫ ν₁ = ν ≫ c)
    (H : IsCouniversalOver P P' S s ν) : IsCouniversalOver P P' S t ν₁ := by
  let E₀ : b ⋙ V₀ ≅ U₀ ⋙ S := eqToIso e₀
  let E₁ : A ⋙ V₁ ≅ U₁ ⋙ S := eqToIso e₁
  have hE₀ (x : B) : P'.IsHomLift (𝟙 s) (E₀.inv.app x) := by
    have := k₀.isHomLift (𝟙 (b.obj x))
    rw [eqToIso.inv, eqToHom_app]
    exact IsHomLift.eqToHom_codomain_lift_id _ (IsHomLift.domain_eq P' (𝟙 s) (V₀.map (𝟙 (b.obj x))))
  have hE₁ (x : C) : P'.IsHomLift (𝟙 t) (E₁.inv.app x) := by
    have := k₁.isHomLift (𝟙 (A.obj x))
    rw [eqToIso.inv, eqToHom_app]
    exact IsHomLift.eqToHom_codomain_lift_id _ (IsHomLift.domain_eq P' (𝟙 t) (V₁.map (𝟙 (A.obj x))))
  -- the comparison of the two sides
  let Φ : U₀ ⋙ S ⟶ p ⋙ A ⋙ V₁ := whiskerRight σ S ≫ whiskerLeft p E₁.inv
  let Ψ : U₀ ⋙ S ⟶ b ⋙ G ⋙ V₁ := E₀.inv ≫ whiskerLeft b τ
  have hΦ (x : B) : P'.IsCocartesian f (Φ.app x) := by
    have h₂ := hS (hσ x)
    have h₃ : P'.IsHomLift (𝟙 t) (E₁.symm.app (p.obj x)).hom := hE₁ _
    exact inferInstanceAs (P'.IsCocartesian f (S.map (σ.app x) ≫ (E₁.symm.app (p.obj x)).hom))
  have hΨ (x : B) : P'.IsCocartesian f (Ψ.app x) := by
    have h₂ := hτ (b.obj x)
    have h₃ : P'.IsHomLift (𝟙 s) (E₀.symm.app x).hom := hE₀ _
    exact inferInstanceAs (P'.IsCocartesian f ((E₀.symm.app x).hom ≫ τ.app (b.obj x)))
  choose i hi using fun x =>
    k₁.exists_iso (x := A.obj (p.obj x)) (y := G.obj (b.obj x)) (hΦ x) (hΨ x)
  have inj {x y : E} {g g' : x ⟶ y} (e : V₁.map g = V₁.map g') : g = g' :=
    (k₁.existsUnique (k₁.isHomLift g')).unique e rfl
  have ext {x : B} {y : E} {g g' : A.obj (p.obj x) ⟶ y}
      (e : Φ.app x ≫ V₁.map g = Φ.app x ≫ V₁.map g') : g = g' := by
    have h₂ := hΦ x
    have h₃ := k₁.isHomLift g
    have h₄ := k₁.isHomLift g'
    exact inj (IsCocartesian.ext P' f (Φ.app x) _ _ e)
  let α : p ⋙ A ≅ b ⋙ G := NatIso.ofComponents i fun {x y} g => ext (by
    have h₂ := Φ.naturality g
    have h₃ := Ψ.naturality g
    simp only [Functor.comp_map] at h₂ h₃
    simp only [Functor.comp_map, Functor.map_comp]
    rw [← reassoc_of% h₂, hi, h₃, reassoc_of% hi])
  have cocart {x y : 𝒴} {φ : x ⟶ y} (_ : P.IsStronglyCocartesian f φ) : P.IsCocartesian f φ :=
    inferInstance
  have cocart' {x y : 𝒵} {φ : x ⟶ y} (_ : P'.IsStronglyCocartesian f φ) : P'.IsCocartesian f φ :=
    inferInstance
  -- the arrows of the fibres
  obtain ⟨R, -, rfl⟩ := h₀.exists_obj ⟨⟨⟩⟩ T (IsHomLift.domain_eq P f a)
  obtain ⟨R₁, -, rfl⟩ := h₁.exists_obj ⟨⟨⟩⟩ T₁ (IsHomLift.codomain_eq P f a)
  obtain ⟨Y, -, rfl⟩ := k₀.exists_obj ⟨⟨⟩⟩ Q (IsHomLift.domain_eq P' f c)
  obtain ⟨Y₁, -, rfl⟩ := k₁.exists_obj ⟨⟨⟩⟩ Q₁ (IsHomLift.codomain_eq P' f c)
  have lift {r : 𝒮} {x y z : 𝒵} (e : x = y) {φ : y ⟶ z} (_ : P'.IsHomLift (𝟙 r) φ) :
      P'.IsHomLift (𝟙 r) (eqToHom e ≫ φ) := inferInstance
  obtain ⟨κ, hκ, -⟩ := k₀.existsUnique (x := b.obj R) (lift (Functor.congr_obj e₀ R) hν)
  obtain ⟨κ₁, hκ₁, -⟩ := k₁.existsUnique (x := A.obj R₁) (lift (Functor.congr_obj e₁ R₁) hν₁)
  obtain ⟨j, hj⟩ := h₁.exists_iso (x := p.obj R) (cocart (hσ R)) (cocart ha)
  obtain ⟨j', hj'⟩ := k₁.exists_iso (x := G.obj Y) (cocart' (hτ Y)) (cocart' hc)
  rw [isCouniversalOver_iff_bijective h₀ k₀ e₀ hκ] at H
  rw [isCouniversalOver_iff_bijective h₁ k₁ e₁ hκ₁]
  have key : A.map j.hom ≫ κ₁ = α.hom.app R ≫ G.map κ ≫ j'.hom := ext (by
    have h₂ : S.map (U₁.map j.hom) ≫ E₁.inv.app R₁ = E₁.inv.app (p.obj R) ≫ V₁.map (A.map j.hom) :=
      E₁.inv.naturality j.hom
    have h₃ : V₀.map κ ≫ τ.app Y = τ.app (b.obj R) ≫ V₁.map (G.map κ) := τ.naturality κ
    have h₄ : Φ.app R = S.map (σ.app R) ≫ E₁.inv.app (p.obj R) := rfl
    have h₅ : Φ.app R ≫ V₁.map (α.hom.app R) = E₀.inv.app R ≫ τ.app (b.obj R) := hi R
    have h₆ : E₀.inv.app R ≫ V₀.map κ = ν := by
      rw [hκ]
      simp [E₀]
    have h₇ : E₁.inv.app R₁ ≫ V₁.map κ₁ = ν₁ := by
      rw [hκ₁]
      simp [E₁]
    simp only [Functor.map_comp]
    rw [reassoc_of% h₅, ← reassoc_of% h₃, reassoc_of% h₆, hj', h₄, Category.assoc, ← reassoc_of% h₂,
      h₇, ← hac, ← hj, S.map_comp, Category.assoc])
  intro M
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((j'.homToEquiv.bijective.comp (h α κ H M)).comp (j.symm.homToEquiv (Z := M)).bijective)
  change (A.map (g ≫ j.inv) ≫ α.hom.app R ≫ G.map κ) ≫ j'.hom = A.map g ≫ κ₁
  rw [Category.assoc, Category.assoc, ← key, ← A.map_comp_assoc, Category.assoc, j.inv_hom_id,
    Category.comp_id]

end

variable {𝒟 : Type w} [Category.{u} 𝒟] {X : SSet.{max w u}} {q : X ⟶ nerve 𝒟}

/-- The homotopy category of a fibre. -/
theorem isFibreFunctor_mapHo (hq : InnerFibration q) (s : 𝒟) :
    IsFibreFunctor (mapHo (fibre q (nerveEquiv.symm s)).ι) (indexFunctor q) s := by
  have := quasicategory_of_innerFibration q
  have := isEquivalence_fibreToFiber q (nerveEquiv.symm s)
  refine ⟨fun _ _ _ φ _ => ((fibreToFiber q (nerveEquiv.symm s)).map φ).2, fun d e he => ?_,
    fun f a b _ _ ψ hψ => ?_⟩
  · obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective e
    exact ⟨HomotopyCategory.mk ⟨x, (vertex_mem_fibre_iff q _ x).2 (nerveEquiv.injective he)⟩, rfl,
      rfl⟩
  · obtain ⟨φ, hφ⟩ := (fibreToFiber q (nerveEquiv.symm s)).map_surjective
      (⟨ψ, hψ⟩ : (fibreToFiber q (nerveEquiv.symm s)).obj a ⟶ (fibreToFiber q _).obj b)
    refine ⟨φ, ⟨IsHomLift.map _ φ, congrArg Functor.Fiber.fiberInclusion.map hφ⟩, fun φ' h => ?_⟩
    exact (fibreToFiber q (nerveEquiv.symm s)).map_injective
      (Functor.Fiber.hom_ext (h.2.trans (congrArg Functor.Fiber.fiberInclusion.map hφ).symm))

/-- **New labels keep couniversal arrows** to modules without labels. -/
theorem IsCouniversalOver.of_newLabels {E₁ E₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
    {q₂ : E₂ ⟶ nerve PlainOperator.{w}} (hq₁ : IsCoCartesianFibration q₁)
    (hq₂ : IsCoCartesianFibration q₂) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (hcc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (h : KeepsCouniversalArrows hΦ) {m : ℕ} {f : PlainOperator.moduleObject.{w} 0 ⟶
      PlainOperator.moduleObject (m + 1)}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0)
    {T T₁ : ((truncation 2).obj E₁).HomotopyCategory}
    {Q Q₁ : ((truncation 2).obj E₂).HomotopyCategory}
    {a : T ⟶ T₁} (ha : (indexFunctor q₁).IsStronglyCocartesian f a) {c : Q ⟶ Q₁}
    (hc : (indexFunctor q₂).IsStronglyCocartesian f c) {ν : (mapHo Φ).obj T ⟶ Q}
    (hν : (indexFunctor q₂).IsHomLift (𝟙 (PlainOperator.moduleObject 0)) ν)
    {ν₁ : (mapHo Φ).obj T₁ ⟶ Q₁}
    (hν₁ : (indexFunctor q₂).IsHomLift (𝟙 (PlainOperator.moduleObject (m + 1))) ν₁)
    (hac : (mapHo Φ).map a ≫ ν₁ = ν ≫ c)
    (H : IsCouniversalOver (indexFunctor q₁) (indexFunctor q₂) (mapHo Φ)
      (PlainOperator.moduleObject 0) ν) :
    IsCouniversalOver (indexFunctor q₁) (indexFunctor q₂) (mapHo Φ)
      (PlainOperator.moduleObject (m + 1)) ν₁ := by
  obtain ⟨p₁, hp₁⟩ := exists_carries hq₁ f (𝟙 _)
  obtain ⟨p₂, hp₂⟩ := exists_carries hq₂ f (𝟙 _)
  obtain ⟨σ, hσ⟩ := mapHo_comp p₁ (fibre q₁ _).ι ▸ hp₁.exists_natTrans_ι hq₁.1
  obtain ⟨τ, hτ⟩ := mapHo_comp p₂ (fibre q₂ _).ι ▸ hp₂.exists_natTrans_ι hq₂.1
  have e (s) : mapHo (InfinityCat.fibreMap Φ hΦ s) ⋙ mapHo (fibre q₂ s).ι =
      mapHo (fibre q₁ s).ι ⋙ mapHo Φ := by
    rw [← mapHo_comp, ← mapHo_comp, InfinityCat.fibreMap, Subcomplex.lift_ι]
  have := hq₁.1
  have := hq₂.1
  have := quasicategory_of_innerFibration q₁
  have := quasicategory_of_innerFibration q₂
  exact .of_keepsCouniversal (isFibreFunctor_mapHo hq₁.1 _) (isFibreFunctor_mapHo hq₁.1 _)
    (isFibreFunctor_mapHo hq₂.1 _) (isFibreFunctor_mapHo hq₂.1 _) (e _) (e _)
      (fun hφ => isStronglyCocartesian_map hq₁ Φ hΦ hcc _ _ hφ) σ hσ τ hτ (h (hf ▸ hp₁) (hf ▸ hp₂))
        ha hc hν hν₁ hac H

end SatakeTheory.MainEquivalence
