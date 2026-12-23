import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.UniverseLift
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Extension

/-!
# Simple objects of a Deligne product of fusion categories

If a monoidal functor on pairs exhibits a fusion category as a Deligne product of two fusion
categories, then the images of the pairs of simple objects are simple and every simple object is
isomorphic to exactly one of them: natural endomorphisms of the identity separate the pairs, and
the images of dual pairs show that their endomorphisms are scalars.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Pair

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C : Type u₃} [Category.{v₃} C] (F : C₁ × C₂ ⥤ C)

/-- A morphism of pairs is mapped to the composite of the images of its components. -/
theorem map_pair {X X' : C₁} {Y Y' : C₂} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (Prod.mkHom f g : (X, Y) ⟶ (X', Y')) =
      ((Functor.curry.obj F).map f).app Y ≫ ((Functor.curry.obj F).obj X').map g := by
  simp [← Functor.map_comp]

end Pair

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [RigidCategory C₁] [IsFusionCategory k C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear k C₂] [RigidCategory C₂] [IsFusionCategory k C₂]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
  {F : C₁ × C₂ ⥤ C}

/-- The image of a pair of simple classes. -/
noncomputable abbrev pairObj (F : C₁ × C₂ ⥤ C) (p : SimpleClass C₁ × SimpleClass C₂) : C :=
  F.obj (p.1.rep, p.2.rep)

variable (hF : IsDeligneProduct k (Functor.curry.obj F))
include hF

omit [IsAlgClosed k] [MonoidalCategory C₁] [MonoidalPreadditive C₁] [MonoidalLinear k C₁]
  [RigidCategory C₁] [IsFusionCategory k C₁] [MonoidalCategory C₂] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] [RigidCategory C₂] [IsFusionCategory k C₂] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C] in
/-- The image of a pair of multiples is the multiple of the image. -/
theorem map_pair_smul {X X' : C₁} {Y Y' : C₂} (a b : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (Prod.mkHom (a • f) (b • g) : (X, Y) ⟶ (X', Y')) =
      (a * b) • F.map (Prod.mkHom f g : (X, Y) ⟶ (X', Y')) := by
  obtain ⟨_, _, -⟩ := hF.isRightExactBilinear.rightExactLinear_left X'
  obtain ⟨_, _, -⟩ := hF.isRightExactBilinear.rightExactLinear_right Y
  rw [map_pair, map_pair, show ((Functor.curry.obj F).map (a • f)).app Y =
      ((Functor.curry.obj F).flip.obj Y).map (a • f) from rfl, Functor.map_smul, Functor.map_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] in
/-- Between different pairs of simple objects every morphism of pairs is mapped to zero. -/
theorem map_pair_eq_zero {p q : SimpleClass C₁ × SimpleClass C₂} (h : p ≠ q)
    (f : p.1.rep ⟶ q.1.rep) (g : p.2.rep ⟶ q.2.rep) :
    F.map (Prod.mkHom f g : (p.1.rep, p.2.rep) ⟶ (q.1.rep, q.2.rep)) = 0 := by
  obtain ⟨_, _, -⟩ := hF.isRightExactBilinear.rightExactLinear_left q.1.rep
  obtain ⟨_, _, -⟩ := hF.isRightExactBilinear.rightExactLinear_right p.2.rep
  rw [map_pair]
  by_cases h1 : p.1 = q.1
  · rw [(isSplittingFamily_simpleRep k).eq_zero _ _ (fun h2 => h (Prod.ext h1 h2)) g,
      Functor.map_zero, comp_zero]
  · rw [show ((Functor.curry.obj F).map f).app p.2.rep =
        ((Functor.curry.obj F).flip.obj p.2.rep).map f from rfl,
      (isSplittingFamily_simpleRep k).eq_zero _ _ h1 f, Functor.map_zero, zero_comp]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] in
/-- The identity of the image of a pair decomposes through the images of pairs of simple
objects. -/
theorem exists_pair_decomposition (X : C₁ × C₂) :
    ∃ (K : Type) (_ : Fintype K) (idx : K → SimpleClass C₁ × SimpleClass C₂)
      (p : ∀ a, X ⟶ ((idx a).1.rep, (idx a).2.rep))
      (q : ∀ a, ((idx a).1.rep, (idx a).2.rep) ⟶ X),
      ∑ a, F.map (p a) ≫ F.map (q a) = 𝟙 (F.obj X) := by
  obtain ⟨X, Y⟩ := X
  obtain ⟨m, i, p, q, hX⟩ := (isSplittingFamily_simpleRep k (C := C₁)).exists_sum_eq_id X
  obtain ⟨n, j, p', q', hY⟩ := (isSplittingFamily_simpleRep k (C := C₂)).exists_sum_eq_id Y
  refine ⟨Fin m × Fin n, inferInstance, fun c => (i c.1, j c.2),
    fun c => Prod.mkHom (p c.1) (p' c.2), fun c => Prod.mkHom (q c.1) (q' c.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [map_pair]
  exact hF.isRightExactBilinear.exists_decomposition p q p' q' hX hY

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] in
open Classical in
/-- Some natural endomorphism of the identity is the identity on the image of one pair of simple
objects and zero on those of the others. -/
theorem exists_endomorphism_id (p : SimpleClass C₁ × SimpleClass C₂) :
    ∃ ε : 𝟭 C ⟶ 𝟭 C, ∀ q, ε.app (pairObj F q) = if q = p then 𝟙 _ else 0 := by
  let G := UniverseLift.up.{max u₁ u₂ u₃ v₁ v₂ v₃ w, max v₁ v₂ v₃ w} C
  obtain ⟨η₀, hη₀⟩ := exists_natTrans_of_decomposition (H := F ⋙ G) (H' := F ⋙ G)
    (w := fun q : SimpleClass C₁ × SimpleClass C₂ => ((q.1.rep, q.2.rep) : C₁ × C₂))
    (fun X => by
      obtain ⟨K, hK, idx, a, b, h⟩ := exists_pair_decomposition hF X
      refine ⟨K, hK, idx, a, b, ?_, ?_⟩ <;>
        simp only [Functor.comp_map, ← Functor.map_comp G, ← Functor.map_sum, h, G.map_id] <;> rfl)
    (fun q => if q = p then 𝟙 _ else 0) (fun q q' f => by
      by_cases hqq : q = q'
      · subst hqq
        split_ifs <;> simp
      · rw [Functor.comp_map, show F.map f = 0 from map_pair_eq_zero hF hqq f.1 f.2, G.map_zero,
          zero_comp, comp_zero])
  obtain ⟨η, hη⟩ := (hF.map_bijective (UniverseLift.{max u₁ u₂ u₃ v₁ v₂ v₃ w, max v₁ v₂ v₃ w} C)
      G G (UniverseLift.isRightExactLinear_up C k) (UniverseLift.isRightExactLinear_up C k)).2
    { app := fun X =>
        { app := fun Y => η₀.app (X, Y)
          naturality := fun Y Y' g => by
            exact η₀.naturality (Prod.mkHom (𝟙 X) g : (X, Y) ⟶ (X, Y')) }
      naturality := fun X X' f => NatTrans.ext <| funext fun Y => by
        exact η₀.naturality (Prod.mkHom f (𝟙 Y) : (X, Y) ⟶ (X', Y)) }
  refine ⟨{ app := fun Z => (η.app Z).down
            naturality := fun Z Z' f => congrArg ULift.down (η.naturality f) }, fun q => ?_⟩
  have h : η.app (pairObj F q) = η₀.app (q.1.rep, q.2.rep) :=
    congrArg (fun t => (t.app q.1.rep).app q.2.rep) hη
  change (η.app (pairObj F q)).down = _
  rw [h, hη₀]
  split_ifs <;> rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C] in
/-- Between the images of different pairs of simple objects every morphism is zero. -/
theorem pairObj_hom_eq_zero {p q : SimpleClass C₁ × SimpleClass C₂} (h : p ≠ q)
    (f : pairObj F p ⟶ pairObj F q) : f = 0 := by
  obtain ⟨ε, hε⟩ := exists_endomorphism_id hF p
  have := ε.naturality f
  rw [hε, hε, if_pos rfl, if_neg h.symm] at this
  simpa using this.symm

/-- Every simple object receives a nonzero morphism from the image of a pair of simple objects. -/
theorem exists_pairObj_hom_ne_zero (z : SimpleClass C) :
    ∃ (p : SimpleClass C₁ × SimpleClass C₂) (f : pairObj F p ⟶ z.rep), f ≠ 0 := by
  classical
  by_contra! hno
  have hC := isSplittingFamily_simpleRep k (C := C)
  obtain ⟨ε, hε⟩ := exists_natTrans_of_decomposition (H := 𝟭 C) (H' := 𝟭 C)
    (w := fun s : SimpleClass C => s.rep)
    (fun X => by
      obtain ⟨n, i, a, b, h⟩ := hC.exists_sum_eq_id X
      exact ⟨Fin n, inferInstance, i, a, b, h, h⟩)
    (fun s => if s = z then 𝟙 _ else 0) (fun s t f => by
      by_cases hst : s = t
      · subst hst
        split_ifs <;> simp
      · simp [hC.eq_zero s t hst f])
  have hpair : ∀ q : SimpleClass C₁ × SimpleClass C₂, ε.app (pairObj F q) = 0 := fun q => by
    obtain ⟨n, i, a, b, h⟩ := hC.exists_sum_eq_id (pairObj F q)
    rw [← Category.id_comp (ε.app _), show 𝟙 ((𝟭 C).obj (pairObj F q)) = _ from h.symm,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Category.assoc,
      show b c ≫ ε.app (pairObj F q) = ε.app (i c).rep ≫ b c from ε.naturality (b c), hε]
    by_cases hc : i c = z
    · subst hc
      rw [hno q (a c), zero_comp]
    · simp [hc]
  have hall : ∀ X : C₁ × C₂, ε.app (F.obj X) = 0 := fun X => by
    obtain ⟨K, _, idx, a, b, h⟩ := exists_pair_decomposition hF X
    rw [← Category.id_comp (ε.app _), show 𝟙 ((𝟭 C).obj (F.obj X)) = _ from h.symm,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Category.assoc, show F.map (b c) ≫ ε.app _ = ε.app _ ≫ F.map (b c) from
      ε.naturality (F.map (b c)), hpair, zero_comp, comp_zero]
  let G := UniverseLift.up.{max u₁ u₂ u₃ v₁ v₂ v₃ w, max v₁ v₂ v₃ w} C
  have h0 : Functor.whiskerRight ε G = 0 := by
    refine (hF.map_bijective (UniverseLift.{max u₁ u₂ u₃ v₁ v₂ v₃ w, max v₁ v₂ v₃ w} C)
      G G (UniverseLift.isRightExactLinear_up C k) (UniverseLift.isRightExactLinear_up C k)).1 ?_
    ext X Y
    change G.map (ε.app (F.obj (X, Y))) = 0
    rw [hall, G.map_zero]
  refine id_nonzero z.rep ?_
  have h1 := congrArg ULift.down (congr_app h0 z.rep)
  change ε.app z.rep = 0 at h1
  rwa [hε, if_pos rfl] at h1

variable [F.Monoidal]

/-- The image of a pair of simple objects has scalar endomorphisms. -/
theorem hasScalarEnd_pairObj (p : SimpleClass C₁ × SimpleClass C₂) :
    HasScalarEnd_o k (pairObj F p) := by
  classical
  let := prodExactPairing p.1.rep (p.1.repᘁ) p.2.rep (p.2.repᘁ)
  let := mapExactPairing F (p.1.rep, p.2.rep) ((p.1.repᘁ : C₁), (p.2.repᘁ : C₂))
  refine HasScalarEnd_o.of_finrank k ?_
  have e : Module.finrank k (pairObj F p ⟶ pairObj F p) = Module.finrank k
      (F.obj (𝟙_ C₁, 𝟙_ C₂) ⟶ F.obj (p.1.rep ⊗ p.1.repᘁ, p.2.rep ⊗ p.2.repᘁ)) :=
    ((HomFinrank.finrank_hom_dual (k := k) (pairObj F p) (F.obj ((p.1.repᘁ : C₁), (p.2.repᘁ : C₂)))
      (pairObj F p) (F.obj ((p.1.repᘁ : C₁), (p.2.repᘁ : C₂)))).symm.trans
      (HomFinrank.finrank_hom_unit_tensor (k := k) (pairObj F p)
        (F.obj ((p.1.repᘁ : C₁), (p.2.repᘁ : C₂)))
        (F.obj ((p.1.repᘁ : C₁), (p.2.repᘁ : C₂)))).symm).trans
      (HomFinrank.finrank_hom_congr (Functor.Monoidal.εIso F)
        (Functor.Monoidal.μIso F (p.1.rep, p.2.rep) ((p.1.repᘁ : C₁), (p.2.repᘁ : C₂))))
  rw [e]
  have one₁ : Module.finrank k (𝟙_ C₁ ⟶ p.1.rep ⊗ p.1.repᘁ) = 1 := by
    rw [HomFinrank.finrank_hom_unit_tensor p.1.rep p.1.repᘁ,
      HomFinrank.finrank_hom_dual p.1.rep p.1.repᘁ p.1.rep p.1.repᘁ,
      finrank_endomorphism_simple_eq_one]
  have one₂ : Module.finrank k (𝟙_ C₂ ⟶ p.2.rep ⊗ p.2.repᘁ) = 1 := by
    rw [HomFinrank.finrank_hom_unit_tensor p.2.rep p.2.repᘁ,
      HomFinrank.finrank_hom_dual p.2.rep p.2.repᘁ p.2.rep p.2.repᘁ,
      finrank_endomorphism_simple_eq_one]
  have ne₁ : η_ p.1.rep p.1.repᘁ ≠ 0 := fun h0 => by
    refine id_nonzero p.1.rep ((cancel_epi (λ_ p.1.rep).hom).1 ?_)
    rw [← cancel_mono (ρ_ p.1.rep).inv, Category.assoc, Category.id_comp,
      ← evaluation_coevaluation (X := p.1.rep) (Y := p.1.repᘁ), h0]
    simp
  have ne₂ : η_ p.2.rep p.2.repᘁ ≠ 0 := fun h0 => by
    refine id_nonzero p.2.rep ((cancel_epi (λ_ p.2.rep).hom).1 ?_)
    rw [← cancel_mono (ρ_ p.2.rep).inv, Category.assoc, Category.id_comp,
      ← evaluation_coevaluation (X := p.2.rep) (Y := p.2.repᘁ), h0]
    simp
  have := simple_unit k (C := C₁)
  have := simple_unit k (C := C₂)
  let u : SimpleClass C₁ × SimpleClass C₂ := (SimpleClass.mk (𝟙_ C₁), SimpleClass.mk (𝟙_ C₂))
  obtain ⟨e₁⟩ := SimpleClass.rep_mk (𝟙_ C₁)
  obtain ⟨e₂⟩ := SimpleClass.rep_mk (𝟙_ C₂)
  refine finrank_eq_one (F.map (Prod.mkHom (η_ p.1.rep p.1.repᘁ) (η_ p.2.rep p.2.repᘁ))) ?_
    fun f => ?_
  · intro h0
    have := mono_of_nonzero_from_simple ne₁
    have := mono_of_nonzero_from_simple ne₂
    obtain ⟨r₁, hr₁⟩ := exists_retraction_of_simple (η_ p.1.rep p.1.repᘁ)
    obtain ⟨r₂, hr₂⟩ := exists_retraction_of_simple (η_ p.2.rep p.2.repᘁ)
    have : 𝟙 (F.obj (𝟙_ C₁, 𝟙_ C₂)) = 0 := by
      have h := congrArg (fun t => t ≫ F.map (Prod.mkHom r₁ r₂)) h0
      simp only [← F.map_comp, zero_comp] at h
      rw [← F.map_id]
      convert h using 2
      exact Prod.ext hr₁.symm hr₂.symm
    have hu : 𝟙 (𝟙_ C) = 0 := by
      rw [← (Functor.Monoidal.εIso F).hom_inv_id, ← Category.comp_id (Functor.Monoidal.εIso F).hom]
      change ((Functor.Monoidal.εIso F).hom ≫ 𝟙 (F.obj (𝟙_ C₁, 𝟙_ C₂))) ≫ _ = 0
      rw [this, comp_zero, zero_comp]
    have := simple_unit k (C := C)
    exact id_nonzero (𝟙_ C) hu
  · obtain ⟨X, hX⟩ : ∃ c : k, f = c • F.map (Prod.mkHom (η_ p.1.rep p.1.repᘁ)
        (η_ p.2.rep p.2.repᘁ)) := by
      obtain ⟨K, _, idx, a, b, h⟩ := exists_pair_decomposition hF
        (p.1.rep ⊗ p.1.repᘁ, p.2.rep ⊗ p.2.repᘁ)
      have hu : ∀ {q : SimpleClass C₁ × SimpleClass C₂}
          (A : (p.1.rep ⊗ p.1.repᘁ, p.2.rep ⊗ p.2.repᘁ) ⟶ (q.1.rep, q.2.rep))
          (B : (q.1.rep, q.2.rep) ⟶ (p.1.rep ⊗ p.1.repᘁ, p.2.rep ⊗ p.2.repᘁ)), u = q →
          ∃ t : k, f ≫ F.map A ≫ F.map B =
            t • F.map (Prod.mkHom (η_ p.1.rep p.1.repᘁ) (η_ p.2.rep p.2.repᘁ)) := by
        rintro q A B rfl
        have hend : HasScalarEnd_o k (F.obj (𝟙_ C₁, 𝟙_ C₂)) :=
          HasScalarEnd_o.of_finrank k ((HomFinrank.finrank_hom_congr (Functor.Monoidal.εIso F)
            (Functor.Monoidal.εIso F)).symm.trans
              (IsFusionCategory.finrank_end_unit (k := k) (C := C)))
        obtain ⟨t₁, ht₁⟩ := (finrank_eq_one_iff_of_nonzero' _ ne₁).1 one₁ (e₁.inv ≫ B.1)
        obtain ⟨t₂, ht₂⟩ := (finrank_eq_one_iff_of_nonzero' _ ne₂).1 one₂ (e₂.inv ≫ B.2)
        let m : F.obj (𝟙_ C₁, 𝟙_ C₂) ⟶ F.obj (𝟙_ C₁, 𝟙_ C₂) :=
          f ≫ F.map A ≫ F.map (Prod.mkHom e₁.hom e₂.hom)
        refine ⟨endScalar k m * (t₁ * t₂), ?_⟩
        calc f ≫ F.map A ≫ F.map B
            = m ≫ F.map (Prod.mkHom (e₁.inv ≫ B.1) (e₂.inv ≫ B.2)) := by
              simp only [m, Category.assoc, ← F.map_comp]
              refine congrArg (f ≫ ·) (congrArg F.map ?_)
              exact congrArg (A ≫ ·) (Prod.ext (by simp [u]) (by simp [u]))
          _ = _ := by
              rw [← ht₁, ← ht₂, map_pair_smul hF, ← endScalar_smul_id (k := k) m,
                Linear.smul_comp, Category.id_comp, smul_smul]
              simp
      have hterm : ∀ c, ∃ t : k, f ≫ F.map (a c) ≫ F.map (b c) =
          t • F.map (Prod.mkHom (η_ p.1.rep p.1.repᘁ) (η_ p.2.rep p.2.repᘁ)) := by
        intro c
        let g : pairObj F u ⟶ pairObj F (idx c) :=
          F.map (Prod.mkHom e₁.hom e₂.hom) ≫ f ≫ F.map (a c)
        have hf : f ≫ F.map (a c) = F.map (Prod.mkHom e₁.inv e₂.inv) ≫ g := by
          have : F.map (Prod.mkHom e₁.inv e₂.inv : (𝟙_ C₁, 𝟙_ C₂) ⟶ _) ≫
              F.map (Prod.mkHom e₁.hom e₂.hom) = 𝟙 _ := by
            rw [← F.map_comp, ← F.map_id]
            exact congrArg F.map (Prod.ext e₁.inv_hom_id e₂.inv_hom_id)
          rw [reassoc_of% this]
        by_cases hc : u = idx c
        · exact hu (a c) (b c) hc
        · refine ⟨0, ?_⟩
          rw [reassoc_of% hf, pairObj_hom_eq_zero hF hc g]
          simp
      choose t ht using hterm
      refine ⟨∑ c, t c, ?_⟩
      rw [Finset.sum_smul, ← Finset.sum_congr rfl fun c _ => ht c, ← Preadditive.comp_sum, h]
      exact (Category.comp_id f).symm
    exact ⟨X, hX.symm⟩

/-- The image of a pair of simple objects is simple. -/
theorem simple_pairObj (p : SimpleClass C₁ × SimpleClass C₂) : Simple (pairObj F p) :=
  have := hasScalarEnd_pairObj hF p
  simple_of_hasScalarEnd k _

/-- The classes of simple objects of the product are the pairs of classes. -/
theorem exists_equiv_simpleClass :
    ∃ e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass C,
      ∀ p, Nonempty ((e p).rep ≅ pairObj F p) := by
  have := simple_pairObj hF
  let φ : SimpleClass C₁ × SimpleClass C₂ → SimpleClass C := fun p => SimpleClass.mk (pairObj F p)
  refine ⟨Equiv.ofBijective φ ⟨fun p q h => ?_, fun z => ?_⟩, fun p => SimpleClass.rep_mk _⟩
  · by_contra hpq
    obtain ⟨i⟩ := SimpleClass.mk_eq_mk_iff.1 h
    refine id_nonzero (pairObj F p) ?_
    rw [← i.hom_inv_id, pairObj_hom_eq_zero hF hpq i.hom, zero_comp]
  · obtain ⟨p, f, hf⟩ := exists_pairObj_hom_ne_zero hF z
    have := isIso_of_hom_simple hf
    exact ⟨p, (SimpleClass.mk_eq_mk_iff.2 ⟨asIso f⟩).trans (SimpleClass.mk_rep z)⟩

end Canon
