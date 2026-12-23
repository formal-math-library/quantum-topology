import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.SuperVector
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVector
import Canon.Other.Proofs.Lemmas.Category.Splitting.FamilyCongr
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braided
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Exists
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Symbols
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.TambaraYamagami.UnitSymbols
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Embeddings of super vector spaces

A category split by the unit and a fermion has bases of its fusion spaces in which all 6j-symbols
are one and the only non-trivial braiding scalar is `-1`. Hence super vector spaces embed onto the
centralizer of any fermion that is centralized by no simple objects but the unit and itself.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe v u v' u'

namespace FusionBases

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {L : Type*} {s : L → C}

/-- A splitting family closed under products up to isomorphism has bases of its fusion spaces. -/
theorem exists_of_iso (h : IsSplittingFamily k s) {op : L → L → L} {unit : L}
    (e : s unit ≅ 𝟙_ C) (hl : ∀ x, op unit x = x) (hr : ∀ x, op x unit = x)
    (m : ∀ x y, Nonempty (s x ⊗ s y ≅ s (op x y))) :
    ∃ B : FusionBases k C (fun x y => {op x y}) unit, B.obj = s := by
  refine exists_of_finrank h e (fun x => by rw [hl]) (fun x => by rw [hr]) (fun x y z hz => ?_)
    fun x y z hz => ?_
  · rw [Finset.mem_singleton] at hz
    subst hz
    rw [HomFinrank.finrank_hom_congr (Iso.refl _) (m x y).some]
    exact h.finrank_end_eq_one _
  · rw [HomFinrank.finrank_hom_congr (Iso.refl _) (m x y).some]
    have : Subsingleton (s z ⟶ s (op x y)) :=
      ⟨fun f g => (h.eq_zero _ _ (fun e => hz (by simp [e])) f).trans
        (h.eq_zero _ _ (fun e => hz (by simp [e])) g).symm⟩
    exact Module.finrank_zero_of_subsingleton

end FusionBases

section TwoLines

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The labels of the unit and the fermion, under exclusive or. -/
abbrev parityFusion (x y : Bool) : Finset Bool :=
  {xor x y}

/-- In a category split by the unit and a fermion there are bases with trivial 6j-symbols in which
the braiding is `-1` on two odd lines and `1` otherwise. -/
theorem exists_parityBases {s : Bool → C} (h : IsSplittingFamily k s) (e : s false ≅ 𝟙_ C)
    (hf : IsFermion (s true)) :
    ∃ (B : FusionBases k C parityFusion false) (R : Bool → Bool → Bool → kˣ), B.obj = s ∧
      B.HasBraiding R ∧
      (∀ x y z w p q, B.symbol x y z w p q =
        if p = xor x y ∧ w = xor p z ∧ q = xor y z ∧ w = xor x q then 1 else 0) ∧
      ∀ x y, R x y (xor x y) = if x && y then -1 else 1 := by
  obtain ⟨B, hB⟩ :=
    FusionBases.exists_of_iso h (op := xor) e Bool.false_xor Bool.xor_false fun x y => by
    obtain ⟨u⟩ := hf.tensor_self
    cases x <;> cases y
    · exact ⟨(e ⊗ᵢ Iso.refl _) ≪≫ λ_ _⟩
    · exact ⟨(e ⊗ᵢ Iso.refl _) ≪≫ λ_ _⟩
    · exact ⟨(Iso.refl _ ⊗ᵢ e) ≪≫ ρ_ _⟩
    · exact ⟨u ≪≫ e.symm⟩
  subst hB
  obtain ⟨R, hR⟩ := B.exists_hasBraiding
  let S := B.fusionSymbols (fun x => by simp) fun x => by simp
  have hfirst : ∀ {y z w}, w ∈ parityFusion y z → B.symbol false y z w y w = 1 := fun hw =>
    S.F_unit_first hw
  have hlast : ∀ {x y w}, w ∈ parityFusion x y → B.symbol x y false w w y = 1 := fun hw =>
    S.F_unit_last hw
  have hmid : ∀ {x z w}, w ∈ parityFusion x z → B.symbol x false z w x z = 1 := fun hw =>
    S.F_unit _ _ _ hw
  have hc : R true true false = -1 := by
    refine Units.ext (B.isSplittingFamily.eq_of_smul_id_eq (i := false) ?_)
    rw [← hR.incl_braiding_proj (by simp), hf.braiding_self]
    simp [B.incl_proj true true false (by simp)]
  have h1 : ∀ x, R x false x = 1 ∧ R false x x = 1 := fun x => by
    have := hR.sum_symbol_mul (x := x) (y := false) (z := false) (w := x) (p := x) (q' := x)
      (by simp) (by simp) (by simp)
    have h' := hR.hexagon_inv (S := S) rfl (fun _ _ _ _ _ _ => rfl) x false false x x x
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    simp [S, hfirst, hlast] at this h'
    exact ⟨this, h'⟩
  have hω : B.symbol true true true true false false = 1 := by
    have h3 := hR.sum_symbol_mul (x := true) (y := true) (z := true) (w := true) (p := false)
      (q' := false) (by simp) (by simp) (by simp)
    simp [(h1 true).1, hc] at h3
    have hne : B.symbol true true true true false false ≠ 0 :=
      S.F_ne_zero_of_unique (by simp [S]) (by simp [S]) (by simp [S])
        fun q hq _ => by simpa [S] using hq
    exact mul_left_cancel₀ hne (h3.trans (mul_one _).symm)
  refine ⟨B, R, rfl, hR, fun x y z w p q => ?_, fun x y => ?_⟩
  · by_cases hp : p = xor x y ∧ w = xor p z ∧ q = xor y z ∧ w = xor x q
    · obtain ⟨rfl, rfl, rfl, -⟩ := hp
      rw [if_pos ⟨rfl, rfl, rfl, by cases x <;> cases y <;> cases z <;> rfl⟩]
      cases x <;> cases y <;> cases z <;>
        first
        | exact hfirst (by simp)
        | exact hlast (by simp)
        | exact hmid (by simp)
        | exact hω
    · rw [if_neg hp, B.symbol_eq_zero]
      simpa using hp
  · cases x <;> cases y <;> simp [hc, (h1 false).1, (h1 true).1, (h1 true).2]

end TwoLines

section Embedding

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

/-- Pairwise non-isomorphic simple objects that exhaust the simple objects split a fusion
category. -/
theorem isSplittingFamily_of_simples {L : Type*} (s : L → C) [∀ b, Simple (s b)]
    (hinj : ∀ a b, Nonempty (s a ≅ s b) → a = b)
    (hall : ∀ X : C, Simple X → ∃ b, Nonempty (X ≅ s b)) : IsSplittingFamily ℂ s := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory ℂ
  have : ∀ X Y : C, Module.Finite ℂ (X ⟶ Y) := IsMultifusionCategory.finiteDimensional_hom
  have hbij : Function.Bijective fun b => SimpleClass.mk (s b) := by
    refine ⟨fun a b h => hinj a b (SimpleClass.mk_eq_mk_iff.1 h), fun t => ?_⟩
    obtain ⟨X, hX, rfl⟩ := SimpleClass.mk_surjective t
    obtain ⟨b, ⟨i⟩⟩ := hall X hX
    exact ⟨b, SimpleClass.mk_eq_mk_iff.2 ⟨i.symm⟩⟩
  exact (isSplittingFamily_rep_equiv ℂ (Equiv.ofBijective _ hbij)).of_equiv_iso (Equiv.refl _)
    fun b => (SimpleClass.rep_mk (s b)).some

variable {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E] [BraidedCategory C]

/-- Super vector spaces embed in a braided fusion category onto a centralizer whose simple
objects are the unit and a fermion. -/
theorem IsSuperVectorCategory.exists_embedding_centralizer (hE : IsSuperVectorCategory E) {f : C}
    (hf : IsFermion f) (hf1 : ¬ Nonempty (f ≅ 𝟙_ C)) (K : ObjectProperty C)
    (hfK : centralizer K f)
    (hcent : ∀ X : C, Simple X → centralizer K X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))
    (ψ : E) [Simple ψ] (hψ : ¬ Nonempty (ψ ≅ 𝟙_ E)) :
    ∃ (ι : E ⥤ C) (_ : ι.Braided) (_ : ι.Additive) (_ : ι.Linear ℂ), ι.Full ∧ ι.Faithful ∧
      ι.essImage = centralizer K ∧ Nonempty (ι.obj ψ ≅ f) := by
  classical
  have := hf.simple
  have := simple_unit ℂ (C := C)
  have := simple_unit ℂ (C := E)
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory ℂ
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteBiproducts E := HasFiniteBiproducts.of_hasFiniteProducts
  let P : ObjectProperty C := centralizer K
  let s : Bool → P.FullSubcategory
    | false => ⟨𝟙_ C, P.prop_unit⟩
    | true => ⟨f, hfK⟩
  have : HasFiniteBiproducts P.FullSubcategory := ⟨fun n => ⟨fun g =>
    let b := biproduct.bicone fun i => (g i).obj
    have hb : P b.pt := by
      intro Y hY
      exact (Centralizes.of_isBilimit_right (biproduct.isBilimit fun i => (g i).obj) fun i =>
        ((g i).property Y hY).symm).symm
    HasBiproduct.mk
      { bicone :=
          { pt := ⟨b.pt, hb⟩
            π := fun i => ObjectProperty.homMk (b.π i)
            ι := fun i => ObjectProperty.homMk (b.ι i)
            ι_π := fun i j => by
              refine P.hom_ext ?_
              change b.ι i ≫ b.π j = _
              rw [b.ι_π]
              split_ifs with h
              · subst h; rfl
              · rfl }
        isBilimit := isBilimitOfTotal _ (P.ι.map_injective (by
          rw [P.ι.map_sum]
          exact IsBilimit.total (biproduct.isBilimit fun i => (g i).obj))) }⟩⟩
  have hspl : IsSplittingFamily ℂ s :=
    { eq_zero := fun i j hij g => P.hom_ext <| by
        change g.hom = 0
        by_contra h
        cases i <;> cases j
        · exact hij rfl
        · have : IsIso g.hom := isIso_of_hom_simple h
          exact hf1 ⟨(asIso g.hom).symm⟩
        · have : IsIso g.hom := isIso_of_hom_simple h
          exact hf1 ⟨asIso g.hom⟩
        · exact hij rfl
      exists_smul := fun i g => by
        have : Simple (s i).obj := by cases i <;> assumption
        have := IsMultifusionCategory.finiteDimensional_hom (k := ℂ) (s i).obj (s i).obj
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (s i).obj) (id_nonzero _)).1
          (finrank_endomorphism_simple_eq_one ℂ (s i).obj) g.hom
        exact ⟨c, P.hom_ext hc.symm⟩
      id_ne_zero := fun i h => by
        have : Simple (s i).obj := by cases i <;> assumption
        exact id_nonzero (s i).obj (congrArg (fun g => g.hom) h)
      id_mem_span := fun X => by
        obtain ⟨n, g, p, q, hg, hqp, htot⟩ :=
          (IsSemisimpleCategory.isSemisimpleObject X.obj).exists_total
        have h : 𝟙 X = ∑ i, ObjectProperty.homMk (p i ≫ q i) := P.ι.map_injective <| by
          rw [P.ι.map_sum]
          exact htot.symm
        rw [h]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hi : centralizer K (g i) := P.prop_of_retract ⟨q i, p i, hqp i⟩ X.property
        rcases hcent (g i) (hg i) hi with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
        · exact Submodule.subset_span ⟨false, ObjectProperty.homMk (p i ≫ e.hom),
            ObjectProperty.homMk (e.inv ≫ q i), P.hom_ext (by simp)⟩
        · exact Submodule.subset_span ⟨true, ObjectProperty.homMk (p i ≫ e.hom),
            ObjectProperty.homMk (e.inv ≫ q i), P.hom_ext (by simp)⟩ }
  have hsf : IsFermion (s true) :=
    { simple := hspl.simple true
      tensor_self := hf.tensor_self.map fun e => P.isoMk e
      braiding_self := P.hom_ext hf.braiding_self }
  obtain ⟨B, R, hBs, hR, hF, hRv⟩ := exists_parityBases hspl (P.isoMk (Iso.refl _)) hsf
  let t : Bool → E
    | false => 𝟙_ E
    | true => ψ
  have : ∀ b, Simple (t b) := fun b => by cases b <;> assumption
  obtain ⟨hψf, hallE⟩ := hE.isFermion ψ hψ
  have htspl : IsSplittingFamily ℂ t := isSplittingFamily_of_simples t
    (fun a b h => by
      cases a <;> cases b
      · rfl
      · exact absurd (h.map Iso.symm) hψ
      · exact absurd h hψ
      · rfl)
    fun X hX => (hallE X hX).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨B', R', hBt, hR', hF', hRv'⟩ := exists_parityBases htspl (Iso.refl _) hψf
  let S : FusionSymbols ℂ Bool := B'.fusionSymbols (fun x => by simp) fun x => by simp
  obtain ⟨G, _, _, _, hG, hobj⟩ := B'.exists_braidedEquivalence_of_symbol_eq S
    (fun x y => B'.fusion_comm x y) R' B (fun _ _ _ _ _ _ => rfl)
    (fun x y z w p q => (hF x y z w p q).trans (hF' x y z w p q).symm)
    (fun x y z hz => hR'.incl_braiding_proj hz)
    (fun x y z hz => by
      obtain rfl : z = xor x y := by simpa [S] using hz
      have he : R' x y (xor x y) = R x y (xor x y) := (hRv' x y).trans (hRv x y).symm
      rw [he]
      exact hR.incl_braiding_proj (by simp))
  let _ : P.ι.Braided := { braided := fun X Y => by simp; rfl }
  refine ⟨G ⋙ P.ι, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_⟩
  · ext X
    refine ⟨fun ⟨Y, ⟨e⟩⟩ => P.prop_of_iso e (G.obj Y).property, fun hX => ?_⟩
    exact ⟨G.objPreimage ⟨X, hX⟩, ⟨P.ι.mapIso (G.objObjPreimageIso ⟨X, hX⟩)⟩⟩
  · obtain ⟨i⟩ := hobj true
    rw [show B'.obj true = ψ from congrFun hBt true, show B.obj true =
      s true from congrFun hBs true]
      at i
    exact ⟨P.ι.mapIso i⟩

/-- Super vector spaces embed in a braided fusion category onto the centralizer of a fermion that
no simple objects centralize but the unit and itself. -/
theorem IsSuperVectorCategory.exists_embedding (hE : IsSuperVectorCategory E) {f : C}
    (hf : IsFermion f) (hf1 : ¬ Nonempty (f ≅ 𝟙_ C))
    (hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))
    (ψ : E) [Simple ψ] (hψ : ¬ Nonempty (ψ ≅ 𝟙_ E)) :
    ∃ (ι : E ⥤ C) (_ : ι.Braided) (_ : ι.Additive) (_ : ι.Linear ℂ), ι.Full ∧ ι.Faithful ∧
      ι.essImage = centralizer (ObjectProperty.singleton f) ∧ Nonempty (ι.obj ψ ≅ f) :=
  hE.exists_embedding_centralizer hf hf1 (ObjectProperty.singleton f)
    (by rintro _ ⟨⟩; exact hf.centralizes_self) (fun X hX h => hcent X hX (h f ⟨()⟩)) ψ hψ

end Embedding

end Canon
