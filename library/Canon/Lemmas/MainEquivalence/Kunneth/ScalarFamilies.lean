import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Module.BigOperators
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Maps to tensor products

Let every object of a monoidal category over a field be a coproduct of compact objects `S i` that
have scalar endomorphisms only and no maps between each other, like the shifts of the field in the
derived category of vector spaces.  Then the maps from `S i` to a tensor product are sums of tensor
products of maps, in one way.

## Main definitions and results

* `MainEquivalence.IsScalarFamily`: the objects `S i`.
* `MainEquivalence.IsScalarFamily.nonempty_iso`: functors are determined by their values there.
* `MainEquivalence.tensorMaps`: tensor products of maps.
* `MainEquivalence.IsScalarFamily.mem_span_tensorMaps`: all maps are sums.
* `MainEquivalence.IsScalarFamily.exists_apply_tensorMaps`: the sums are unique.
-/

universe w

noncomputable section

open CategoryTheory Limits MonoidalCategory Triangulated.CompactThick

namespace MainEquivalence

section Scalars

variable {k I P : Type*} [Field k] [Category* P] [Preadditive P] [Linear k P]

/-- Maps from a compact object to a coproduct are finite sums. -/
theorem exists_eq_sum_of_isColimit {J : Type w} {Y : J → P} {V : P} {u : ∀ j, Y j ⟶ V}
    (hu : IsColimit (Cofan.mk V u)) {U : P} (hU : factorsFiniteSums.{w} P U) (a : U ⟶ V) :
    ∃ (s : Finset J) (b : ∀ j, U ⟶ Y j), a = ∑ j ∈ s, b j ≫ u j := by
  have : HasCoproduct Y := ⟨⟨_, hu⟩⟩
  let e : ∐ Y ≅ V := (colimit.isColimit _).coconePointUniqueUpToIso hu
  have he (j) : Sigma.ι Y j ≫ e.hom = u j :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hu ⟨j⟩
  obtain ⟨s, hs⟩ := hU Y (a ≫ e.inv)
  refine ⟨s, fun j => a ≫ e.inv ≫ sigmaProj Y j, ?_⟩
  rw [← cancel_mono e.inv, ← hs, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by simp [← he]

variable (k) in
/-- All objects are coproducts of the compact objects `S i`, which have scalar endomorphisms only
and no maps between each other. -/
structure IsScalarFamily (S : I → P) : Prop where
  eq_zero : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0
  eq_smul : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 _
  compact : ∀ i, factorsFiniteSums.{w} P (S i)
  exists_isColimit : ∀ V, ∃ (J : Type w) (n : J → I) (u : ∀ j, S (n j) ⟶ V),
    Nonempty (IsColimit (Cofan.mk V u))

namespace IsScalarFamily

variable {S : I → P} (hS : IsScalarFamily.{w} k S)

include hS

/-- Functionals on the maps from `S i` are maps to it. -/
theorem exists_comp_eq_smul {V : P} {i : I} (φ : Module.Dual k (S i ⟶ V)) :
    ∃ p : V ⟶ S i, ∀ a, a ≫ p = φ a • 𝟙 _ := by
  classical
  obtain ⟨J, n, u, ⟨hu⟩⟩ := hS.exists_isColimit V
  let p := hu.desc (Cofan.mk (S i) fun j => if h : n j = i then
    φ (eqToHom (congrArg S h.symm) ≫ u j) • eqToHom (congrArg S h) else 0)
  refine ⟨p, fun a => ?_⟩
  obtain ⟨s, b, rfl⟩ := exists_eq_sum_of_isColimit hu (hS.compact i) a
  rw [Preadditive.sum_comp, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : u j ≫ p = if h : n j = i then φ (eqToHom (congrArg S h.symm) ≫ u j) •
    eqToHom (congrArg S h) else 0 := hu.fac _ ⟨j⟩
  rw [Category.assoc, hp]
  by_cases h : n j = i
  · obtain ⟨c, hc⟩ := hS.eq_smul i (b j ≫ eqToHom (congrArg S h))
    have hb : b j = c • eqToHom (congrArg S h.symm) := by
      rw [← cancel_mono (eqToHom (congrArg S h)), hc, Linear.smul_comp, eqToHom_trans, eqToHom_refl]
    rw [dif_pos h, hb, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, map_smul,
      eqToHom_trans, eqToHom_refl, smul_smul, smul_eq_mul]
  · rw [dif_neg h, hS.eq_zero _ _ (Ne.symm h) (b j), zero_comp, zero_comp, map_zero, zero_smul]

end IsScalarFamily

end Scalars

section Functors

variable {k I P C : Type*} [Field k] [Category* P] [Preadditive P] [Linear k P] [Category* C]
  [Preadditive C] [Linear k C] {S : I → P} (hS : IsScalarFamily.{w} k S) {F G : P ⥤ C} [F.Additive]
  [F.Linear k] [G.Additive] [G.Linear k] (α : ∀ i, F.obj (S i) ⟶ G.obj (S i))

include hS

/-- Maps between the values at the objects `S i` extend to all objects. -/
theorem IsScalarFamily.exists_natTrans [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] :
    ∃ t : F ⟶ G, ∀ i, t.app (S i) = α i := by
  choose J n u hu using hS.exists_isColimit
  let hF (V : P) := isColimitCofanMkObjOfIsColimit F _ _ (hu V).some
  let t (V : P) : F.obj V ⟶ G.obj V := (hF V).desc (Cofan.mk _ fun j => α (n V j) ≫ G.map (u V j))
  have ht (V) (j : J V) : F.map (u V j) ≫ t V = α (n V j) ≫ G.map (u V j) := (hF V).fac _ ⟨j⟩
  have h₁ {i j} (b : S i ⟶ S j) : F.map b ≫ α j = α i ≫ G.map b := by
    by_cases h : i = j
    · subst h
      obtain ⟨c, rfl⟩ := hS.eq_smul i b
      simp
    · rw [hS.eq_zero i j h b, F.map_zero, G.map_zero, zero_comp, comp_zero]
  have h₂ {i V} (x : S i ⟶ V) : F.map x ≫ t V = α i ≫ G.map x := by
    obtain ⟨s, b, rfl⟩ := exists_eq_sum_of_isColimit (hu V).some (hS.compact i) x
    rw [F.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.map_comp, G.map_comp, Category.assoc, ht, ← Category.assoc, h₁, Category.assoc]
  refine ⟨⟨t, fun V W f => (hF V).hom_ext fun ⟨j⟩ => ?_⟩, fun i => ?_⟩
  · change F.map (u V j) ≫ F.map f ≫ t W = F.map (u V j) ≫ t V ≫ G.map f
    rw [← Category.assoc, ← F.map_comp, h₂, ← Category.assoc (F.map (u V j)), ht, Category.assoc,
      G.map_comp]
  · simpa using h₂ (𝟙 (S i))

omit [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] in
/-- Natural transformations that agree at the objects `S i` agree. -/
theorem IsScalarFamily.natTrans_ext [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    {s t : F ⟶ G} (h : ∀ i, s.app (S i) = t.app (S i)) : s = t := by
  ext V
  obtain ⟨J, n, u, ⟨hu⟩⟩ := hS.exists_isColimit V
  refine (isColimitCofanMkObjOfIsColimit F _ _ hu).hom_ext fun ⟨j⟩ => ?_
  exact (s.naturality (u j)).trans ((congrArg (· ≫ _) (h _)).trans (t.naturality (u j)).symm)

/-- **Functors with isomorphic values at the objects `S i`** are isomorphic. -/
theorem IsScalarFamily.nonempty_iso [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] (α : ∀ i, F.obj (S i) ≅ G.obj (S i)) :
    Nonempty (F ≅ G) := by
  obtain ⟨s, hs⟩ := hS.exists_natTrans fun i => (α i).hom
  obtain ⟨t, ht⟩ := hS.exists_natTrans fun i => (α i).inv
  exact ⟨⟨s, t, hS.natTrans_ext fun i => by simp [hs, ht], hS.natTrans_ext fun i => by
    simp [hs, ht]⟩⟩

end Functors

variable {k P : Type*} [Field k] [Category* P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]

variable (k) in
/-- Tensor products of maps, after a fixed map. -/
def tensorMaps {A B C : P} (σ : C ⟶ A ⊗ B) (K L : P) :
    (A ⟶ K) →ₗ[k] (B ⟶ L) →ₗ[k] (C ⟶ K ⊗ L) :=
  LinearMap.mk₂ k (fun a b => σ ≫ (a ⊗ₘ b)) (by simp [tensorHom_def]) (by simp [tensorHom_def])
    (by simp [tensorHom_def]) (by simp [tensorHom_def])

/-- They are natural. -/
theorem tensorMaps_comp {A B C : P} (σ : C ⟶ A ⊗ B) {K K' L L' : P} (f : K ⟶ K') (g : L ⟶ L')
    (a : A ⟶ K) (b : B ⟶ L) :
    tensorMaps k σ K' L' (a ≫ f) (b ≫ g) = tensorMaps k σ K L a b ≫ (f ⊗ₘ g) := by
  change σ ≫ (_ ⊗ₘ _) = (σ ≫ _) ≫ _
  rw [Category.assoc, tensorHom_comp_tensorHom]

section Span

variable {I : Type*} {S : I → P} (hS : IsScalarFamily.{w} k S) {U : P} {S' : I → P}
  (σ : ∀ i, U ≅ S i ⊗ S' i)

include hS

/-- **Maps to a tensor product** are sums of tensor products of maps. -/
theorem IsScalarFamily.mem_span_tensorMaps [∀ i, (tensorLeft (S i)).Full] {K L : P}
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorRight L)]
    (hU : factorsFiniteSums.{w} P U) (x : U ⟶ K ⊗ L) :
    x ∈ Submodule.span k {y | ∃ i a b, y = tensorMaps k (σ i).hom K L a b} := by
  obtain ⟨J, n, u, ⟨hu⟩⟩ := hS.exists_isColimit K
  obtain ⟨s, b, rfl⟩ := exists_eq_sum_of_isColimit
    (isColimitCofanMkObjOfIsColimit (tensorRight L) _ u hu) hU x
  refine sum_mem fun j _ => Submodule.subset_span ⟨n j, u j, ?_⟩
  obtain ⟨c, hc⟩ := (tensorLeft (S (n j))).map_surjective ((σ (n j)).inv ≫ b j)
  have h : b j = (σ (n j)).hom ≫ S (n j) ◁ c := by
    rw [show S (n j) ◁ c = _ from hc, Iso.hom_inv_id_assoc]
  exact ⟨c, by rw [h, Category.assoc]; exact congrArg _ (tensorHom_def' _ _).symm⟩

/-- **Tensor products of maps are independent**: a functional on the maps to the first factor gives
a map to those to the second factor. -/
theorem IsScalarFamily.exists_apply_tensorMaps [∀ i, (tensorLeft (S i)).IsEquivalence] {K L : P}
    {i : I} (φ : Module.Dual k (S i ⟶ K)) :
    ∃ r : (U ⟶ K ⊗ L) →ₗ[k] (S' i ⟶ L), (∀ a b, r (tensorMaps k (σ i).hom K L a b) = φ a • b) ∧
      ∀ j, j ≠ i → ∀ a b, r (tensorMaps k (σ j).hom K L a b) = 0 := by
  obtain ⟨p, hp⟩ := hS.exists_comp_eq_smul φ
  have : (tensorLeft (S i)).Linear k := ⟨fun f c => MonoidalLinear.whiskerLeft_smul _ c f⟩
  let e : (S' i ⟶ L) ≃ₗ[k] (S i ⊗ S' i ⟶ S i ⊗ L) := .ofBijective
    ((tensorLeft (S i)).mapLinearMap k)
    ((Functor.FullyFaithful.ofFullyFaithful (tensorLeft (S i))).map_bijective _ _)
  refine ⟨e.symm ∘ₗ Linear.leftComp k _ (σ i).inv ∘ₗ Linear.rightComp k _ (p ▷ L),
    fun a b => e.symm_apply_eq.2 ?_, fun j hj a b => e.symm_apply_eq.2 ?_⟩
  · change (σ i).inv ≫ ((σ i).hom ≫ (a ⊗ₘ b)) ≫ p ▷ L = S i ◁ (φ a • b)
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hp,
      Category.comp_id]
    simp [tensorHom_def]
  · change (σ i).inv ≫ ((σ j).hom ≫ (a ⊗ₘ b)) ≫ p ▷ L = e 0
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hS.eq_zero _ _ hj (a ≫ p),
      map_zero]
    simp [tensorHom_def]

end Span

end MainEquivalence

end
