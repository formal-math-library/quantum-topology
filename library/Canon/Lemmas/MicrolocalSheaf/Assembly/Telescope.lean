import Canon.Lemmas.MicrolocalSheaf.Assembly.TriangleLemmas
import Canon.Lemmas.MicrolocalSheaf.Derived.Coproduct
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Sums and telescopes in triangulated categories

A family of morphisms `ι j : A j ⟶ S` is a sum when morphisms out of `S` are families of morphisms
out of the summands. In the derived category of an abelian category with exact sums every family
has a sum, and functors induced by exact functors preserving sums preserve them. When the maps of
a sequence are invertible from some term on, that term maps isomorphically to the telescope.
-/

universe w₁ w₂ t v₁ v₂ u₁ u₂

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]

/-- The morphisms `ι j` exhibit `S` as the sum of the objects `A j`. -/
def IsSumOf {J : Type t} {A : J → C} {S : C} (ι : ∀ j, A j ⟶ S) : Prop :=
  ∀ Y, Function.Bijective fun (f : S ⟶ Y) j ↦ ι j ≫ f

namespace IsSumOf

variable {J : Type t} {A : J → C} {S : C} {ι : ∀ j, A j ⟶ S} (h : IsSumOf ι)
include h

/-- Morphisms out of a sum agree when they agree on the summands. -/
theorem hom_ext {Y : C} {f g : S ⟶ Y} (e : ∀ j, ι j ≫ f = ι j ≫ g) : f = g :=
  (h Y).1 (funext e)

/-- A family of morphisms out of the summands gives one out of the sum. -/
theorem exists_desc {Y : C} (f : ∀ j, A j ⟶ Y) : ∃ g : S ⟶ Y, ∀ j, ι j ≫ g = f j :=
  ((h Y).2 f).imp fun _ hg j ↦ congrFun hg j

/-- A sum is preserved by an equivalence with chosen inverse. -/
theorem map_equivalence {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    IsSumOf fun j ↦ e.functor.map (ι j) := fun Y ↦ by
  have heq : (fun (f : e.functor.obj S ⟶ Y) j ↦ e.functor.map (ι j) ≫ f) =
      (fun g j ↦ (e.toAdjunction.homEquiv (A j) Y).symm (g j)) ∘
        (fun f j ↦ ι j ≫ f) ∘ e.toAdjunction.homEquiv S Y := by
    funext f j
    simp [Adjunction.homEquiv_naturality_left_symm]
  rw [heq]
  exact (Equiv.piCongrRight fun j ↦ (e.toAdjunction.homEquiv (A j) Y).symm).bijective.comp
    ((h _).comp (Equiv.bijective _))

/-- A shift of a sum is a sum. -/
theorem shift [HasShift C ℤ] (m : ℤ) : IsSumOf fun j ↦ (ι j)⟦m⟧' :=
  h.map_equivalence (shiftEquiv C m)

/-- A functor that keeps a sum and is bijective on morphisms out of each summand is bijective on
morphisms out of the sum. -/
theorem map_bijective {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    (hF : IsSumOf fun j ↦ F.map (ι j)) {Y : C}
    (hb : ∀ j, Function.Bijective (F.map : (A j ⟶ Y) → _)) :
    Function.Bijective (F.map : (S ⟶ Y) → _) := by
  refine (Function.Bijective.of_comp_iff' (hF (F.obj Y)) _).1 ?_
  have heq : (fun (f : F.obj S ⟶ F.obj Y) j ↦ F.map (ι j) ≫ f) ∘ F.map =
      (fun g j ↦ F.map (g j)) ∘ (fun (f : S ⟶ Y) j ↦ ι j ≫ f) := by
    funext f j
    simp
  rw [heq]
  exact (Equiv.piCongrRight fun j ↦ Equiv.ofBijective _ (hb j)).bijective.comp (h Y)

end IsSumOf

/-- A recursion `f n = c n + s n ≫ f (n + 1)` has a solution with a prescribed term, from which on
the maps `s n` are invertible. -/
theorem exists_sequence [Preadditive C] {Y : C} (N : ℕ) :
    ∀ {A : ℕ → C} (s : ∀ n, A n ⟶ A (n + 1)), (∀ n, N ≤ n → IsIso (s n)) →
      ∀ (a : A N ⟶ Y) (c : ∀ n, A n ⟶ Y),
        ∃ f : ∀ n, A n ⟶ Y, f N = a ∧ ∀ n, f n = c n + s n ≫ f (n + 1) := by
  induction N with
  | zero =>
    intro A s hs a c
    have := fun n ↦ hs n (Nat.zero_le n)
    let f : ∀ n, A n ⟶ Y := fun n ↦ Nat.rec a (fun m fm ↦ inv (s m) ≫ (fm - c m)) n
    refine ⟨f, rfl, fun n ↦ ?_⟩
    change f n = c n + s n ≫ inv (s n) ≫ (f n - c n)
    rw [IsIso.hom_inv_id_assoc, add_sub_cancel]
  | succ N ih =>
    intro A s hs a c
    obtain ⟨f', hf', hrec⟩ := ih (A := fun n ↦ A (n + 1)) (fun n ↦ s (n + 1))
      (fun n hn ↦ hs (n + 1) (by omega)) a (fun n ↦ c (n + 1))
    refine ⟨fun n ↦ Nat.casesOn (motive := fun n ↦ A n ⟶ Y) n (c 0 + s 0 ≫ f' 0) f', hf', ?_⟩
    rintro (_ | n)
    · rfl
    · exact hrec n

/-- A solution of the homogeneous recursion with a zero term, from which on the maps are
invertible, vanishes. -/
theorem eq_zero_of_sequence [Preadditive C] {Y : C} {A : ℕ → C} (s : ∀ n, A n ⟶ A (n + 1)) (N : ℕ)
    (hs : ∀ n, N ≤ n → IsIso (s n)) (f : ∀ n, A n ⟶ Y) (hf : ∀ n, f n = s n ≫ f (n + 1))
    (hN : f N = 0) (n : ℕ) : f n = 0 := by
  by_cases hn : N ≤ n
  · induction n, hn using Nat.le_induction with
    | base => exact hN
    | succ n hn ih =>
      have := hs n hn
      rw [← cancel_epi (s n), ← hf n, ih, comp_zero]
  · refine Nat.decreasingInduction (motive := fun m _ ↦ f m = 0) (fun m _ hm ↦ ?_) hN
      (le_of_not_ge hn)
    rw [hf m, hm, comp_zero]

section Telescope

variable [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {A : ℕ → C} {S : C} {ι : ∀ n, A n ⟶ S}

/-- In the telescope of a sequence, a term from which on the maps are invertible maps
isomorphically to the cone. -/
theorem isIso_telescope_of_eventually (s : ∀ n, A n ⟶ A (n + 1)) (hι : IsSumOf ι)
    (T : Triangle C) (hT : T ∈ distTriang C) (a : S ≅ T.obj₁) (b : S ≅ T.obj₂)
    (hmor : ∀ n, ι n ≫ a.hom ≫ T.mor₁ = (ι n - s n ≫ ι (n + 1)) ≫ b.hom)
    (N : ℕ) (hs : ∀ n, N ≤ n → IsIso (s n)) :
    IsIso (ι N ≫ b.hom ≫ T.mor₂) := by
  let d : S ⟶ S := a.hom ≫ T.mor₁ ≫ b.inv
  have hd : ∀ n, ι n ≫ d = ι n - s n ≫ ι (n + 1) := fun n ↦ by
    simp [d, reassoc_of% hmor n]
  -- morphisms out of the sum are hit by precomposition with `d`, also after shifting
  have hsurj : ∀ {Y : C} (f : S ⟶ Y), ∃ g, d ≫ g = f := fun {Y} f ↦ by
    obtain ⟨g, -, hg⟩ := exists_sequence N s hs 0 (fun n ↦ ι n ≫ f)
    obtain ⟨g', hg'⟩ := hι.exists_desc g
    refine ⟨g', hι.hom_ext fun n ↦ ?_⟩
    rw [reassoc_of% hd n, Preadditive.sub_comp, Category.assoc, hg', hg', hg n, add_sub_cancel_right]
  have hsurj' : ∀ {Y : C} (k : T.obj₁⟦(1 : ℤ)⟧ ⟶ Y), ∃ k', k = T.mor₁⟦(1 : ℤ)⟧' ≫ k' :=
    fun {Y} k ↦ by
    let adj := (shiftEquiv C (1 : ℤ)).toAdjunction
    obtain ⟨g, hg⟩ := hsurj (a.hom ≫ adj.homEquiv _ _ k)
    have e : T.mor₁ ≫ b.inv ≫ g = adj.homEquiv _ _ k := by
      rw [← cancel_epi a.hom, ← hg]; simp [d]
    exact ⟨(adj.homEquiv _ _).symm (b.inv ≫ g),
      ((adj.homEquiv _ _).symm_apply_apply k).symm.trans
        ((congrArg (adj.homEquiv _ _).symm e.symm).trans (adj.homEquiv_naturality_left_symm _ _))⟩
  have key : ∀ Y, Function.Bijective fun (h : T.obj₃ ⟶ Y) ↦ (ι N ≫ b.hom ≫ T.mor₂) ≫ h := by
    intro Y
    constructor
    · intro h₁ h₂ e
      have e' : (ι N ≫ b.hom ≫ T.mor₂) ≫ (h₁ - h₂) = 0 := by
        simpa [Preadditive.comp_sub, sub_eq_zero] using e
      let f : ∀ n, A n ⟶ Y := fun n ↦ ι n ≫ b.hom ≫ T.mor₂ ≫ (h₁ - h₂)
      have hf : ∀ n, f n = s n ≫ f (n + 1) := fun n ↦ by
        have hz : ι n ≫ a.hom ≫ T.mor₁ ≫ T.mor₂ ≫ (h₁ - h₂) = 0 := by
          simp [comp_distTriang_mor_zero₁₂_assoc _ hT]
        rw [reassoc_of% hmor n] at hz
        rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc] at hz
        exact hz
      have h0 : T.mor₂ ≫ (h₁ - h₂) = 0 := by
        rw [← cancel_epi b.hom, comp_zero]
        exact hι.hom_ext fun n ↦ (eq_zero_of_sequence s N hs f hf
          (by simpa [f] using e') n).trans (comp_zero).symm
      obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ T hT _ h0
      obtain ⟨k', rfl⟩ := hsurj' k
      rw [← sub_eq_zero, hk, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
    · intro y
      obtain ⟨f, hfN, hf⟩ := exists_sequence N s hs y (fun _ ↦ 0)
      obtain ⟨g, hg⟩ := hι.exists_desc f
      have h0 : T.mor₁ ≫ b.inv ≫ g = 0 := by
        rw [← cancel_epi a.hom, comp_zero]
        refine hι.hom_ext fun n ↦ ?_
        rw [comp_zero, reassoc_of% hmor n]
        simp [Preadditive.sub_comp, hg, hf n]
      obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ T hT (b.inv ≫ g) h0
      refine ⟨h, ?_⟩
      simp [← hh, hg, hfN]
  obtain ⟨r, hr⟩ := (key (A N)).2 (𝟙 _)
  replace hr : (ι N ≫ b.hom ≫ T.mor₂) ≫ r = 𝟙 _ := hr
  exact ⟨r, hr, (key T.obj₃).1 (by
    change (ι N ≫ b.hom ≫ T.mor₂) ≫ _ = (ι N ≫ b.hom ≫ T.mor₂) ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])⟩

end Telescope

end CategoryTheory

namespace DerivedCategory

open CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C] {J : Type t}
  [HasColimitsOfShape (Discrete J) C] [HasExactColimitsOfShape (Discrete J) C]

/-- A sum of complexes is a sum in the derived category. -/
theorem isSumOf_sumInclusion (A : J → CochainComplex C ℤ) :
    IsSumOf fun j ↦ Q.map (sumInclusion A j) := fun Y ↦ by
  have e := Q.objObjPreimageIso Y
  refine ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩
  · rw [← cancel_mono e.inv, ← sub_eq_zero]
    refine eq_zero_of_sumInclusion _ fun j ↦ ?_
    have hj : Q.map (sumInclusion A j) ≫ f = Q.map (sumInclusion A j) ≫ g := congrFun h j
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, hj, sub_self]
  · obtain ⟨φ, hφ⟩ := exists_of_sumInclusion (A := A) fun j ↦ f j ≫ e.inv
    exact ⟨φ ≫ e.hom, funext fun j ↦ by simp [reassoc_of% hφ j]⟩

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  [HasColimitsOfShape (Discrete J) B] [HasExactColimitsOfShape (Discrete J) B]
  (G : C ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesColimitsOfShape (Discrete J) G]

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} B] [HasExactColimitsOfShape (Discrete J) C]
  [HasExactColimitsOfShape (Discrete J) B] [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/-- An exact functor preserving sums commutes with sums of complexes. -/
theorem isIso_sumDesc_map (A : J → CochainComplex C ℤ) :
    IsIso (sumDesc fun j ↦ (G.mapHomologicalComplex _).map (sumInclusion A j)) := by
  have : ∀ n, IsIso ((sumDesc fun j ↦
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (sumInclusion A j)).f n) := fun n ↦ by
    let hc := isColimitOfPreserves G (colimit.isColimit ((familyComplex A).X n))
    let A' := fun j ↦ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (A j)
    let L : G.obj ((sumComplex A).X n) ⟶ (sumComplex A').X n :=
      hc.desc (Cocone.mk ((sumComplex A').X n)
        { app := fun j ↦ (sumInclusion A' j.as).f n
          naturality := fun ⟨i⟩ ⟨j⟩ g ↦ by
            obtain rfl : i = j := Discrete.eq_of_hom g
            rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm })
    have hL : ∀ j, G.map ((sumInclusion A j).f n) ≫ L = (sumInclusion A' j).f n :=
      fun j ↦ hc.fac _ ⟨j⟩
    have hP : ∀ j, (sumInclusion A' j).f n ≫ (sumDesc fun j ↦
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (sumInclusion A j)).f n =
        G.map ((sumInclusion A j).f n) := fun j ↦ by
      rw [← HomologicalComplex.comp_f, sumInclusion_desc]
      rfl
    have hext : ∀ {Z : B} {f g : G.obj ((sumComplex A).X n) ⟶ Z},
        (∀ j, G.map ((sumInclusion A j).f n) ≫ f = G.map ((sumInclusion A j).f n) ≫ g) → f = g :=
      fun h ↦ hc.hom_ext fun ⟨j⟩ ↦ h j
    refine ⟨L, sumComplex_degree_hom_ext fun j ↦ ?_, hext fun j ↦ ?_⟩
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ L) (hP j)).trans ((hL j).trans (Category.comp_id _).symm))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hL j)).trans ((hP j).trans (Category.comp_id _).symm))
  exact HomologicalComplex.Hom.isIso_of_components _

omit [HasExactColimitsOfShape (Discrete J) C] in
/-- The functor on derived categories induced by an exact functor preserving sums preserves sums
of complexes. -/
theorem isSumOf_map_sumInclusion (A : J → CochainComplex C ℤ) :
    IsSumOf fun j ↦ G.mapDerivedCategory.map (Q.map (sumInclusion A j)) := by
  have := isIso_sumDesc_map G A
  intro Y
  let φ := G.mapDerivedCategoryFactors
  let e : G.mapDerivedCategory.obj (Q.obj (sumComplex A)) ≅
      Q.obj (sumComplex fun j ↦ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (A j)) :=
    φ.app _ ≪≫ (Q.mapIso (asIso (sumDesc fun j ↦
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (sumInclusion A j)))).symm
  have he : ∀ j, G.mapDerivedCategory.map (Q.map (sumInclusion A j)) ≫ e.hom =
      φ.hom.app _ ≫ Q.map (sumInclusion
        (fun j ↦ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (A j)) j) := fun j ↦ by
    dsimp [e]
    rw [G.mapDerivedCategoryFactors_hom_naturality_assoc]
    congr 1
    rw [← Q.map_comp]
    congr 1
    rw [IsIso.comp_inv_eq, sumInclusion_desc]
  have h := isSumOf_sumInclusion fun j ↦ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (A j)
  have heq : (fun (f : G.mapDerivedCategory.obj (Q.obj (sumComplex A)) ⟶ Y) j ↦
      G.mapDerivedCategory.map (Q.map (sumInclusion A j)) ≫ f) =
      (fun g j ↦ φ.hom.app (A j) ≫ g j) ∘ (fun f j ↦ Q.map (sumInclusion _ j) ≫ f) ∘
        e.homFromEquiv := by
    funext f j
    simp [Iso.homFromEquiv, ← reassoc_of% he j]
  rw [heq]
  exact (Equiv.piCongrRight fun j ↦ (φ.app (A j)).symm.homFromEquiv).bijective.comp
    ((h Y).comp e.homFromEquiv.bijective)

end DerivedCategory
