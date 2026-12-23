import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.FusionBases.MonoidalIso
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.Condensation
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SixteenFoldBases

/-!
# Uniqueness of the minimal modular extensions of super vector spaces

Two minimal modular extensions of super vector spaces with positive dimensions and the same
central charge are equivalent: the equivalence that matches their bases carries one image of the
fermion to the other, and two embeddings of super vector spaces with the same image of the fermion
are monoidally isomorphic.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v u

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

section Functors

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

/-- Two fully faithful linear monoidal functors out of super vector spaces with isomorphic images
of the fermion are monoidally isomorphic. -/
theorem IsSuperVectorCategory.exists_monoidal_natIso (hE : IsSuperVectorCategory E)
    (F G : E ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    [G.Monoidal] [G.Additive] [G.Linear ℂ] [G.Full] [G.Faithful]
    (ψ : E) [Simple ψ] (hψ : ¬ Nonempty (ψ ≅ 𝟙_ E)) (ξ : F.obj ψ ≅ G.obj ψ) :
    ∃ η : F ≅ G, NatTrans.IsMonoidal η.hom := by
  classical
  have := simple_unit ℂ (C := E)
  obtain ⟨hψf, hallE⟩ := hE.isFermion ψ hψ
  let t : Bool → E
    | false => 𝟙_ E
    | true => ψ
  have : ∀ b, Simple (t b) := fun b => by cases b <;> assumption
  have hspl : IsSplittingFamily ℂ t := isSplittingFamily_of_simples t
    (fun a b h => by
      cases a <;> cases b
      · rfl
      · exact absurd (h.map Iso.symm) hψ
      · exact absurd h hψ
      · rfl)
    fun X hX => (hallE X hX).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨B, R, hB, -, -, -⟩ := exists_parityBases hspl (Iso.refl _) hψf
  have hl : ∀ x, parityFusion false x = {x} := fun x => by simp
  have hr : ∀ x, parityFusion x false = {x} := fun x => by simp
  let uF : F.obj (B.obj false) ≅ 𝟙_ D := F.mapIso B.unitIso ≪≫ (Functor.Monoidal.εIso F).symm
  let uG : G.obj (B.obj false) ≅ 𝟙_ D := G.mapIso B.unitIso ≪≫ (Functor.Monoidal.εIso G).symm
  let e : B.obj true ≅ ψ := eqToIso (congrFun hB true)
  let ξ' : F.obj (B.obj true) ≅ G.obj (B.obj true) := F.mapIso e ≪≫ ξ ≪≫ (G.mapIso e).symm
  have hp : B.proj true true false ≫ B.incl true true false = 𝟙 _ := by
    simpa [parityFusion] using B.total true true
  let π : B.obj true ⊗ B.obj true ≅ B.obj false :=
    { hom := B.proj true true false, inv := B.incl true true false, hom_inv_id := hp,
      inv_hom_id := B.incl_proj true true false (by simp) }
  let p : F.obj (B.obj true) ⊗ F.obj (B.obj true) ≅ G.obj (B.obj false) :=
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso π ≪≫ uF ≪≫ uG.symm
  let q : F.obj (B.obj true) ⊗ F.obj (B.obj true) ≅ G.obj (B.obj false) :=
    (ξ' ⊗ᵢ ξ') ≪≫ Functor.Monoidal.μIso G _ _ ≪≫ G.mapIso π
  obtain ⟨s, hs⟩ : ∃ s : ℂ, q.hom = s • p.hom := by
    obtain ⟨g, hg⟩ := G.map_surjective (p.inv ≫ q.hom)
    obtain ⟨s, rfl⟩ := B.isSplittingFamily.exists_smul false g
    rw [G.map_smul, G.map_id] at hg
    exact ⟨s, by rw [← p.hom_inv_id_assoc q.hom, ← hg, Linear.comp_smul, Category.comp_id]⟩
  have hs0 : s ≠ 0 := fun h => B.isSplittingFamily.id_ne_zero false (G.map_injective (by
    rw [h, zero_smul] at hs
    rw [G.map_id, ← q.inv_hom_id, hs, comp_zero, G.map_zero]))
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq s⁻¹ (n := 2) two_pos
  have hc0 : c ≠ 0 := fun h => by simp [h, eq_comm, hs0] at hc
  let φ : ∀ x, F.obj (B.obj x) ≅ G.obj (B.obj x)
    | false => uF ≪≫ uG.symm
    | true =>
      { hom := c • ξ'.hom
        inv := c⁻¹ • ξ'.inv
        hom_inv_id := by simp [smul_smul, hc0]
        inv_hom_id := by simp [smul_smul, hc0] }
  refine B.exists_monoidal_natIso φ ?_ fun x y z hz => ?_
  · simp [φ, uF, uG]
  obtain rfl : z = xor x y := by simpa using hz
  have hleft : ∀ x, μ F (B.obj false) (B.obj x) ≫ F.map (B.proj false x x) ≫ (φ x).hom =
      ((φ false).hom ⊗ₘ (φ x).hom) ≫ μ G (B.obj false) (B.obj x) ≫
        G.map (B.proj false x x) := fun x => by
    have key : ∀ (H : E ⥤ D) [H.Monoidal], μ H (B.obj false) (B.obj x) ≫
        H.map (B.proj false x x) =
          (H.map B.unitIso.hom ≫ Functor.OplaxMonoidal.η H) ▷ H.obj (B.obj x) ≫
            (λ_ (H.obj (B.obj x))).hom := fun H _ => by
      rw [B.proj_unit_left hl, H.map_comp, ← μ_natural_left_assoc, comp_whiskerRight,
        Category.assoc, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc]
    rw [reassoc_of% (key F), key G, tensorHom_def, Category.assoc, ← whisker_exchange_assoc,
      ← leftUnitor_naturality, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
    congr 2
    simp [φ, uF, uG]
  have hright : ∀ x, μ F (B.obj x) (B.obj false) ≫ F.map (B.proj x false x) ≫ (φ x).hom =
      ((φ x).hom ⊗ₘ (φ false).hom) ≫ μ G (B.obj x) (B.obj false) ≫
        G.map (B.proj x false x) := fun x => by
    have key : ∀ (H : E ⥤ D) [H.Monoidal], μ H (B.obj x) (B.obj false) ≫
        H.map (B.proj x false x) =
          H.obj (B.obj x) ◁ (H.map B.unitIso.hom ≫ Functor.OplaxMonoidal.η H) ≫
            (ρ_ (H.obj (B.obj x))).hom := fun H _ => by
      rw [B.proj_unit_right hr, H.map_comp, ← μ_natural_right_assoc, whiskerLeft_comp,
        Category.assoc, Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
    rw [reassoc_of% (key F), key G, tensorHom_def', Category.assoc, whisker_exchange_assoc,
      ← rightUnitor_naturality, whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
    congr 2
    simp [φ, uF, uG]
  cases x
  · cases y
    · exact hleft false
    · exact hleft true
  cases y
  · exact hright true
  show μ F _ _ ≫ F.map (B.proj true true false) ≫ (φ false).hom =
    ((c • ξ'.hom) ⊗ₘ (c • ξ'.hom)) ≫ μ G _ _ ≫ G.map (B.proj true true false)
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← tensorHom_def, Linear.smul_comp]
  change p.hom = (c * c) • q.hom
  rw [hs, smul_smul, ← sq, hc, inv_mul_cancel₀ hs0, one_smul]

end Functors

open Test.Ising in
/-- Minimal modular extensions of super vector spaces with positive dimensions and the same
central charge are equivalent. -/
theorem IsSuperVectorCategory.isEquivalent_of_charge_eq (hE : IsSuperVectorCategory E)
    (M N : MinimalModularExtension E)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier)
    (h : (letI := M.ribbon; multiplicativeCentralCharge M.carrier) =
      (letI := N.ribbon; multiplicativeCentralCharge N.carrier)) : M.IsEquivalent N := by
  let := M.ribbon
  let := N.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass N.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : HasFiniteBiproducts M.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteBiproducts N.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨ψ, hf, -⟩ := hE.exists_fermion
  have := hf.simple
  have hψ1 : ¬ Nonempty (ψ ≅ 𝟙_ E) := fun ⟨e⟩ => Test.not_isFermion_of_iso_unit e hf
  have hfM := M.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ ψ)
  have hfN := N.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ ψ)
  have := hfM.simple
  have := hfN.simple
  have hcM := fun X (_ : Simple X) hX => M.nonempty_iso_of_centralizes hE ψ hψ1 X hX
  have hcN := fun X (_ : Simple X) hX => N.nonempty_iso_of_centralizes hE ψ hψ1 X hX
  have hSM : IsUnit (sMatrix ℂ M.carrier) := M.isModular.isUnit_sMatrix
  have hSN : IsUnit (sMatrix ℂ N.carrier) := N.isModular.isUnit_sMatrix
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = multiplicativeCentralCharge M.carrier := ⟨_, rfl⟩
  suffices hF : ∃ (F : M.carrier ⥤ N.carrier) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
      (_ : F.IsEquivalence), Nonempty (F.obj (M.incl.obj ψ) ≅ N.incl.obj ψ) by
    obtain ⟨F, _, _, _, _, ⟨i⟩⟩ := hF
    obtain ⟨η, hη⟩ := hE.exists_monoidal_natIso (M.incl ⋙ F) N.incl ψ hψ1 i
    exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, η, hη⟩
  rcases hfM.charge_cases hM hcM hSM with ⟨h8, -⟩ | ⟨h8, -⟩
  · rw [← hθ] at h8
    have h1 : 1 + θ ^ 4 ≠ 0 := fun h => by
      have : θ ^ 8 = 1 := by linear_combination (θ ^ 4 - 1) * h
      norm_num [h8] at this
    obtain ⟨D, hD⟩ := IsingSymbols.exists_datum (τ := θ ^ 2 / (1 + θ ^ 4)) (by
      field_simp
      linear_combination -h8)
    obtain ⟨r, -, hr, hr'⟩ := IsingSymbols.exists_root h8 hD
    let j : ℂˣ := Units.mk0 (θ ^ 4) (pow_ne_zero 4 (by rintro rfl; norm_num at h8))
    obtain ⟨B, ⟨a⟩, hs, hR⟩ := hfM.exists_isingBases hM hcM hSM h8 hθ.symm hD (j := j) rfl hr hr'
    obtain ⟨B', ⟨a'⟩, hs', hR'⟩ :=
      hfN.exists_isingBases hN hcN hSN h8 (h ▸ hθ.symm) hD (j := j) rfl hr hr'
    obtain ⟨F, _, _, _, hF, hobj⟩ := B.exists_braidedEquivalence_of_symbol_eq D.fusionSymbols
      (fun x y => B.fusion_comm x y) (braidingScalar D j r) B' hs hs'
      (fun x y z hz => hR.incl_braiding_proj hz) fun x y z hz => hR'.incl_braiding_proj hz
    exact ⟨F, inferInstance, inferInstance, inferInstance, hF,
      ⟨F.mapIso a.symm ≪≫ (hobj _).some ≪≫ a'⟩⟩
  · rw [← hθ] at h8
    obtain ⟨e, he⟩ : ∃ e : Bool, θ ^ 4 = if e then -1 else 1 := by
      rcases mul_self_eq_one_iff.1 (by rw [← h8]; ring : θ ^ 4 * θ ^ 4 = 1) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let u : ℂˣ := Units.mk0 θ (by rintro rfl; norm_num at h8)
    have hu : u ^ 4 = if e then -1 else 1 := Units.ext (by cases e <;> simpa [u] using he)
    obtain ⟨B, ⟨a⟩, hs, hR⟩ := hfM.exists_pointedBases hM hcM hSM hu hθ.symm
    obtain ⟨B', ⟨a'⟩, hs', hR'⟩ := hfN.exists_pointedBases hN hcN hSN hu (h ▸ hθ.symm)
    obtain ⟨F, _, _, _, hF, hobj⟩ := B.exists_braidedEquivalence_of_symbol_eq
      (PointedCocycle.symbols (PointedCocycle.isAbelianCocycle_standard hu))
      (fun x y => B.fusion_comm x y)
      (PointedCocycle.braiding (PointedCocycle.standardBraiding u)) B' hs hs'
      (fun x y z hz => hR.incl_braiding_proj hz) fun x y z hz => hR'.incl_braiding_proj hz
    exact ⟨F, inferInstance, inferInstance, inferInstance, hF,
      ⟨F.mapIso a.symm ≪≫ (hobj _).some ≪≫ a'⟩⟩

end Canon
