import Canon.LanglandsSatake.ConvolutionPairing
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Convolution.PairingClauses
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows

/-!
# A product is determined by its universal classes

Let `A` and `B` be objects of the Satake category.  An object `T` with classes
`μ^* L T → L A ⊠ L B` along the multiplications of the loop torsors that are universal in the sense
of `LanglandsSatake.IsUniversalPairing` is determined: two such objects are isomorphic by the map
that carries the classes of one to those of the other, and it is the only one.  The isomorphisms are
natural, so two monoidal structures with convolution pairings have naturally isomorphic products.

## Main definitions

* `SatakeTheory.IsUniversalProduct`

## Main results

* `SatakeTheory.exists_comparison`: the isomorphism, and that it is unique.
* `SatakeTheory.exists_comparison_tensorObj`, `SatakeTheory.nonempty_tensorObj_iso`,
  `SatakeTheory.exists_comp_tensorHom_eq`: the products of two monoidal structures.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

section Abstract

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] [Abelian D] [HasExt.{u} D]
  (L : B ⥤ C) (F : C ⥤ D) {E : D}

/-- A family preceded by the images of two maps is preceded by that of their composite. -/
theorem gradedPre_map_comp {S T T' : B} (f : S ⟶ T) (g : T ⟶ T')
    (z : ∀ n, Abelian.Ext (F.obj (L.obj T')) E n) :
    gradedPre (F.map (L.map (f ≫ g))) z =
      gradedPre (F.map (L.map f)) (gradedPre (F.map (L.map g)) z) := by
  rw [L.map_comp, F.map_comp]
  exact funext fun _ => (Abelian.Ext.mk₀_comp_mk₀_assoc _ _ _).symm

/-- A family preceded by an identity is the family. -/
theorem gradedPre_map_id {T : B} (z : ∀ n, Abelian.Ext (F.obj (L.obj T)) E n) :
    gradedPre (F.map (L.map (𝟙 T))) z = z := by
  rw [L.map_id, F.map_id]
  exact funext fun n => Abelian.Ext.mk₀_id_comp (z n)

/-- **Objects with universal families are isomorphic by exactly one map that respects them.** -/
theorem existsUnique_isIso_of_bijOn {T T' : B} {z : ∀ n, Abelian.Ext (F.obj (L.obj T)) E n}
    {z' : ∀ n, Abelian.Ext (F.obj (L.obj T')) E n}
    {K : Set (∀ n, Abelian.Ext (F.obj (L.obj T)) E n)}
    {K' : Set (∀ n, Abelian.Ext (F.obj (L.obj T')) E n)}
    (h : Set.BijOn (fun f : T ⟶ T => gradedPre (F.map (L.map f)) z) Set.univ K)
    (h₁ : Set.BijOn (fun f : T' ⟶ T => gradedPre (F.map (L.map f)) z) Set.univ K')
    (h₂ : Set.BijOn (fun f : T ⟶ T' => gradedPre (F.map (L.map f)) z') Set.univ K)
    (h' : Set.BijOn (fun f : T' ⟶ T' => gradedPre (F.map (L.map f)) z') Set.univ K') :
    ∃ f : T ⟶ T', IsIso f ∧ gradedPre (F.map (L.map f)) z' = z ∧
      ∀ g : T ⟶ T', gradedPre (F.map (L.map g)) z' = z → g = f := by
  have m : z ∈ K := gradedPre_map_id L F z ▸ h.mapsTo (Set.mem_univ (𝟙 T))
  have m' : z' ∈ K' := gradedPre_map_id L F z' ▸ h'.mapsTo (Set.mem_univ (𝟙 T'))
  obtain ⟨f, -, hf⟩ := h₂.surjOn m
  obtain ⟨g, -, hg⟩ := h₁.surjOn m'
  dsimp only at hf hg
  refine ⟨f, ⟨g, ?_, ?_⟩, hf, fun g' hg' =>
    h₂.injOn (Set.mem_univ _) (Set.mem_univ _) (hg'.trans hf.symm)⟩
  · refine h.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [gradedPre_map_comp, hg, hf, gradedPre_map_id]
  · refine h'.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [gradedPre_map_comp, hf, hg, gradedPre_map_id]

end Abstract

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The classes `ψ : μ^* L T → L A ⊠ L B` are universal among those of the right codimensions at all
windows that are far enough apart. -/
structure IsUniversalProduct (A B T : ρ.SatakeCategory P)
    (ψ : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T.obj c))) (liftPair ρ P A B a b c) n) : Prop where
  /-- Following the classes is a bijection. -/
  exists_bijOn : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y →
    VanishesOffLevel ρ P (c - a) c Y → Set.BijOn
      (fun f : Y ⟶ StableSystem.obj T.obj c =>
        gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f)) (ψ a b c))
      Set.univ
      (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) ((graphLift ρ a c).obj Y)
        (liftPair ρ P A B a b c) : Set _)

/-- A universal pairing consists of universal products. -/
theorem isUniversalPairing_iff_isUniversalProduct [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n} :
    IsUniversalPairing ρ P ψ ↔ ∀ A B, IsUniversalProduct ρ P A B (A ⊗ B) (ψ A B) :=
  ⟨fun h A B => ⟨h A B⟩, fun h A B => (h A B).1⟩

variable {ρ P}

/-- The maps of two objects are those of their members at every level where both live. -/
theorem bijective_memberMap {a c : ℕ} {A B : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ c - a)
    (hB : satakeLevel ρ P B ≤ c - a) : Function.Bijective (memberMap ρ P hA hB) := by
  refine ⟨fun f g h => ObjectProperty.hom_ext _ ?_, fun g => ?_⟩
  · rw [← extendHom_memberMap ρ P hA hB f, ← extendHom_memberMap ρ P hA hB g, h]
  · refine ⟨ObjectProperty.homMk (StableSystemCat.extendHom (start_le_of_satakeLevel_le hA)
      (start_le_of_satakeLevel_le hB) g), (bijective_extendHom_member
        (start_le_of_satakeLevel_le hA) (start_le_of_satakeLevel_le hB)).1 ?_⟩
    exact extendHom_memberMap ρ P hA hB _

/-- Members of maps compose. -/
theorem memberMap_comp {a c : ℕ} {A B D : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ c - a)
    (hB : satakeLevel ρ P B ≤ c - a) (hD : satakeLevel ρ P D ≤ c - a) (f : A ⟶ B) (g : B ⟶ D) :
    memberMap ρ P hA hD (f ≫ g) = memberMap ρ P hA hB f ≫ memberMap ρ P hB hD g := by
  refine (bijective_extendHom_member (start_le_of_satakeLevel_le hA)
    (start_le_of_satakeLevel_le hD)).1 ((extendHom_memberMap ρ P hA hD (f ≫ g)).trans ?_)
  rw [← StableSystemCat.extendHom_comp _ (start_le_of_satakeLevel_le hB) _,
    extendHom_memberMap, extendHom_memberMap]
  rfl

/-- The member of an identity is one. -/
theorem memberMap_id {a c : ℕ} {A : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ c - a) :
    memberMap ρ P hA hA (𝟙 A) = 𝟙 _ :=
  (bijective_extendHom_member (start_le_of_satakeLevel_le hA)
    (start_le_of_satakeLevel_le hA)).1 ((extendHom_memberMap ρ P hA hA (𝟙 A)).trans
      (StableSystemCat.extendHom_id _).symm)

/-- The class of a map into a universal product at a window. -/
abbrev classAlong {a b c : ℕ} {A B T Y : ρ.SatakeCategory P} (hY : satakeLevel ρ P Y ≤ c - a)
    (hT : satakeLevel ρ P T ≤ c - a) (f : Y ⟶ T)
    (z : ∀ n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T.obj c))) (liftPair ρ P A B a b c) n) :
    ∀ n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj Y.obj c))) (liftPair ρ P A B a b c) n :=
  gradedPre ((modulePullback (graphComp ρ a b c)).map
    ((graphLift ρ a c).map (memberMap ρ P hY hT f))) z

/-- **A product is determined by its universal classes**: at all windows far enough apart exactly one
map takes the classes of one product to those of the other, and it is an isomorphism. -/
theorem exists_comparison {A B T T' : ρ.SatakeCategory P}
    {ψ : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T.obj c))) (liftPair ρ P A B a b c) n}
    {ψ' : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T'.obj c))) (liftPair ρ P A B a b c) n}
    (h : IsUniversalProduct ρ P A B T ψ) (h' : IsUniversalProduct ρ P A B T' ψ') :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      ∃ (hT : satakeLevel ρ P T ≤ c - a) (hT' : satakeLevel ρ P T' ≤ c - a) (f : T ⟶ T'),
        IsIso f ∧ classAlong hT hT' f (ψ' a b c) = ψ a b c ∧
          ∀ g : T ⟶ T', classAlong hT hT' g (ψ' a b c) = ψ a b c → g = f := by
  obtain ⟨n₁, h₁⟩ := h.exists_bijOn
  obtain ⟨n₂, h₂⟩ := h'.exists_bijOn
  refine ⟨n₁ + n₂ + satakeLevel ρ P T + satakeLevel ρ P T', fun a b c hab hbc => ?_⟩
  have hT : satakeLevel ρ P T ≤ c - a := by omega
  have hT' : satakeLevel ρ P T' ≤ c - a := by omega
  have hac : a ≤ c := by omega
  have w := (windowModules_iff hac).1 (windowModules_member hac hT)
  have w' := (windowModules_iff hac).1 (windowModules_member hac hT')
  obtain ⟨f, i, hf, uf⟩ := existsUnique_isIso_of_bijOn
    (graphLift ρ a c) (modulePullback (graphComp ρ a b c))
    (h₁ a b c (by omega) (by omega) _ w.1 w.2) (h₁ a b c (by omega) (by omega) _ w'.1 w'.2)
    (h₂ a b c (by omega) (by omega) _ w.1 w.2) (h₂ a b c (by omega) (by omega) _ w'.1 w'.2)
  obtain ⟨u, rfl⟩ := (bijective_memberMap hT hT').2 f
  refine ⟨hT, hT', u, ?_, hf, fun g hg => (bijective_memberMap hT hT').1 (uf _ hg)⟩
  obtain ⟨v, hv⟩ := (bijective_memberMap hT' hT).2 (inv (memberMap ρ P hT hT' u))
  exact ⟨v, (bijective_memberMap hT hT).1 (by rw [memberMap_comp hT hT' hT, hv, memberMap_id]; simp),
    (bijective_memberMap hT' hT').1 (by rw [memberMap_comp hT' hT hT', hv, memberMap_id]; simp)⟩

/-- The class of a composite. -/
theorem classAlong_comp {a b c : ℕ} {A B S T Y : ρ.SatakeCategory P}
    (hY : satakeLevel ρ P Y ≤ c - a) (hS : satakeLevel ρ P S ≤ c - a)
    (hT : satakeLevel ρ P T ≤ c - a) (f : Y ⟶ S) (g : S ⟶ T)
    (z : ∀ n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T.obj c))) (liftPair ρ P A B a b c) n) :
    classAlong hY hT (f ≫ g) z = classAlong hY hS f (classAlong hS hT g z) := by
  unfold classAlong
  rw [memberMap_comp hY hS hT]
  exact gradedPre_map_comp (graphLift ρ a c) (modulePullback (graphComp ρ a b c)) _ _ z

/-- A map into a universal product is known by its class. -/
theorem IsUniversalProduct.exists_injective {A B T : ρ.SatakeCategory P}
    {ψ : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T.obj c))) (liftPair ρ P A B a b c) n}
    (h : IsUniversalProduct ρ P A B T ψ) : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      ∀ (Y : ρ.SatakeCategory P) (hY : satakeLevel ρ P Y ≤ c - a) (hT : satakeLevel ρ P T ≤ c - a),
        Function.Injective fun f : Y ⟶ T => classAlong hY hT f (ψ a b c) := by
  obtain ⟨n₀, h₀⟩ := h.exists_bijOn
  refine ⟨n₀, fun a b c hab hbc Y hY hT f g e => (bijective_memberMap hY hT).1 ?_⟩
  have hac : a ≤ c := by omega
  have w := (windowModules_iff hac).1 (windowModules_member hac hY)
  exact (h₀ a b c hab hbc _ w.1 w.2).injOn (Set.mem_univ _) (Set.mem_univ _) e

/-- The squares of a natural pairing, for the members of the product of two maps. -/
theorem exists_classAlong_tensorHom [M : MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (h : IsNaturalPairing ρ P ψ) {A A' B B' : ρ.SatakeCategory P} {f : A ⟶ A'} {g : B ⟶ B'}
    {fs : StableSystem.compatibleFamilies k A.obj A'.obj}
    {gs : StableSystem.compatibleFamilies k B.obj B'.obj} (hf : StableSystem.Hom.mk fs = f.hom)
    (hg : StableSystem.Hom.mk gs = g.hom) :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ (hT : satakeLevel ρ P (A ⊗ B) ≤ c - a)
      (hT' : satakeLevel ρ P (A' ⊗ B') ≤ c - a),
        gradedPre ((modulePullback (graphComp ρ a b c)).map
            ((graphLift ρ a c).map (memberMap ρ P hT hT' (f ⊗ₘ g)))) (ψ A' B' a b c) =
          gradedPost (ψ A B a b c)
            (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
                ((graphLift ρ b c).map (fs.1 c))).app _ ≫
              ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
                ((graphLift ρ a b).map (gs.1 b))) := by
  obtain ⟨hs, hh⟩ := StableSystem.Hom.mk_surjective (f ⊗ₘ g).hom
  obtain ⟨n₁, h₁⟩ := h.exists_eq hf hg hh
  obtain ⟨n₂, h₂⟩ := exists_satakeMember_map_eq ρ P (f ⊗ₘ g) hs hh
  refine ⟨n₁ + n₂, fun a b c hab hbc hT hT' => ?_⟩
  have e : memberMap ρ P hT hT' (f ⊗ₘ g) = hs.1 c := h₂ a c (by omega) (by omega) hT hT'
  rw [e]
  exact h₁ a b c (by omega) (by omega)

section Natural

variable {A A' B B' S S' T T' : ρ.SatakeCategory P}
  {ψ : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
    ((graphLift ρ a c).obj (StableSystem.obj S.obj c))) (liftPair ρ P A B a b c) n}
  {ψ' : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
    ((graphLift ρ a c).obj (StableSystem.obj S'.obj c))) (liftPair ρ P A' B' a b c) n}
  {φ : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
    ((graphLift ρ a c).obj (StableSystem.obj T.obj c))) (liftPair ρ P A B a b c) n}
  {φ' : ∀ a b c n : ℕ, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
    ((graphLift ρ a c).obj (StableSystem.obj T'.obj c))) (liftPair ρ P A' B' a b c) n}

/-- **The comparisons of two products are natural**: they commute with maps `p : S ⟶ S'` and
`q : T ⟶ T'` that the classes take to the same map of `L A ⊠ L B`. -/
theorem exists_comp_eq_comp (h : IsUniversalProduct ρ P A' B' T' φ') (p : S ⟶ S') (q : T ⟶ T')
    (r : ∀ a b c, liftPair ρ P A B a b c ⟶ liftPair ρ P A' B' a b c)
    (hp : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ (hS : satakeLevel ρ P S ≤ c - a)
      (hS' : satakeLevel ρ P S' ≤ c - a), classAlong hS hS' p (ψ' a b c) =
        gradedPost (ψ a b c) (r a b c))
    (hq : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ (hT : satakeLevel ρ P T ≤ c - a)
      (hT' : satakeLevel ρ P T' ≤ c - a), classAlong hT hT' q (φ' a b c) =
        gradedPost (φ a b c) (r a b c)) :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ (hS : satakeLevel ρ P S ≤ c - a)
      (hS' : satakeLevel ρ P S' ≤ c - a) (hT : satakeLevel ρ P T ≤ c - a)
      (hT' : satakeLevel ρ P T' ≤ c - a) (u : S ⟶ T) (v : S' ⟶ T'),
        classAlong hS hT u (φ a b c) = ψ a b c → classAlong hS' hT' v (φ' a b c) = ψ' a b c →
          u ≫ q = p ≫ v := by
  obtain ⟨n₀, h₀⟩ := h.exists_injective
  obtain ⟨n₁, h₁⟩ := hp
  obtain ⟨n₂, h₂⟩ := hq
  refine ⟨n₀ + n₁ + n₂, fun a b c hab hbc hS hS' hT hT' u v hu hv =>
    h₀ a b c (by omega) (by omega) S hS hT' ?_⟩
  dsimp only
  rw [classAlong_comp hS hT hT', classAlong_comp hS hS' hT', hv,
    h₁ a b c (by omega) (by omega) hS hS', h₂ a b c (by omega) (by omega) hT hT', ← hu]
  exact (gradedPre_gradedPost ((modulePullback (graphComp ρ a b c)).map
    ((graphLift ρ a c).map (memberMap ρ P hS hT u))) (φ a b c) (r a b c)).symm

end Natural

section Monoidal

variable (M M' : MonoidalCategory (ρ.SatakeCategory P))
  {ψ : letI := M; ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  {ψ' : letI := M'; ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

/-- **Convolution pairings determine the product**: at all windows far enough apart exactly one map
between the products of two monoidal structures takes one pairing to the other, and it is an
isomorphism. -/
theorem exists_comparison_tensorObj (hψ : letI := M; IsConvolutionPairing ρ P ψ)
    (hψ' : letI := M'; IsConvolutionPairing ρ P ψ') (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      ∃ (hT : satakeLevel ρ P (M.tensorObj A B) ≤ c - a)
        (hT' : satakeLevel ρ P (M'.tensorObj A B) ≤ c - a)
        (f : M.tensorObj A B ⟶ M'.tensorObj A B), IsIso f ∧
          classAlong hT hT' f (ψ' A B a b c) = ψ A B a b c ∧
            ∀ g : M.tensorObj A B ⟶ M'.tensorObj A B,
              classAlong hT hT' g (ψ' A B a b c) = ψ A B a b c → g = f :=
  exists_comparison ⟨hψ.2.1 A B⟩ ⟨hψ'.2.1 A B⟩

/-- The products of two monoidal structures with convolution pairings are isomorphic. -/
theorem nonempty_tensorObj_iso (hψ : letI := M; IsConvolutionPairing ρ P ψ)
    (hψ' : letI := M'; IsConvolutionPairing ρ P ψ') (A B : ρ.SatakeCategory P) :
    Nonempty (M.tensorObj A B ≅ M'.tensorObj A B) := by
  obtain ⟨n₀, h₀⟩ := exists_comparison_tensorObj M M' hψ hψ' A B
  obtain ⟨-, -, f, _, -⟩ := h₀ 0 n₀ (n₀ + n₀) (by omega) (by omega)
  exact ⟨asIso f⟩

/-- **The comparisons of the products of two monoidal structures are natural**: they commute with
the products of maps. -/
theorem exists_comp_tensorHom_eq (hψ : letI := M; IsConvolutionPairing ρ P ψ)
    (hψ' : letI := M'; IsConvolutionPairing ρ P ψ') {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A')
    (g : B ⟶ B') : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      ∀ (hS : satakeLevel ρ P (M.tensorObj A B) ≤ c - a)
        (hS' : satakeLevel ρ P (M.tensorObj A' B') ≤ c - a)
        (hT : satakeLevel ρ P (M'.tensorObj A B) ≤ c - a)
        (hT' : satakeLevel ρ P (M'.tensorObj A' B') ≤ c - a)
        (u : M.tensorObj A B ⟶ M'.tensorObj A B) (v : M.tensorObj A' B' ⟶ M'.tensorObj A' B'),
          classAlong hS hT u (ψ' A B a b c) = ψ A B a b c →
            classAlong hS' hT' v (ψ' A' B' a b c) = ψ A' B' a b c →
              u ≫ M'.tensorHom f g = M.tensorHom f g ≫ v := by
  have h' : IsUniversalProduct ρ P A' B' (M'.tensorObj A' B') (ψ' A' B') := ⟨hψ'.2.1 A' B'⟩
  obtain ⟨fs, hf⟩ := StableSystem.Hom.mk_surjective f.hom
  obtain ⟨gs, hg⟩ := StableSystem.Hom.mk_surjective g.hom
  exact exists_comp_eq_comp h' (M.tensorHom f g) (M'.tensorHom f g) _
    (exists_classAlong_tensorHom (M := M) (ψ := ψ) hψ.1 hf hg)
    (exists_classAlong_tensorHom (M := M') (ψ := ψ') hψ'.1 hf hg)

end Monoidal

end SatakeTheory

end
