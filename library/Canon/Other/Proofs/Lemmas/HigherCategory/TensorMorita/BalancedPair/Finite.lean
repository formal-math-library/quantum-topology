import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Universal
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Morphisms out of a pair of projective objects

Out of a pair of projective objects the morphisms of balanced pairs form a finite module, spanned
by the representatives at one generator of `C`, and they are right exact in each half of the
target.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction ExactPairing
open scoped TensorProduct

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]

omit [Abelian M] [Linear k M] in
/-- In a rigid category acting by an object from the right is right exact. -/
theorem preservesFiniteColimits_actionRight [RigidCategory C] (c : C) :
    PreservesFiniteColimits (MonoidalRightAction.actionRight M c) := by
  have := (actionRightAdjunction (M := M) c (cᘁ)).leftAdjoint_preservesColimits
  infer_instance

omit [Abelian M] [Linear k M] in
/-- The action of a rigid category from the right keeps projective objects projective. -/
theorem projective_actionRight [RigidCategory C] (m : M) [hm : Projective m] (c : C) :
    Projective (m ⊙ᵣ c) := by
  have := preservesFiniteColimits_actionRight (M := M) (cᘁ)
  exact (actionRightAdjunction (M := M) c (cᘁ)).map_projective m hm

omit [Abelian N] [Linear k N] in
/-- The action of a rigid category from the left keeps projective objects projective. -/
theorem projective_actionLeft [RigidCategory C] (n : N) [hn : Projective n] (c : C) :
    Projective (c ⊙ₗ n) := by
  have := preservesFiniteColimits_actionLeft (M := N) (ᘁc)
  exact (actionLeftAdjunction (M := N) (ᘁc) c).map_projective n hn

namespace BalancedPair

variable {x y z : BalancedPair k C M N}

section Generator

variable [Abelian C] [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]

/-- A representative at a generator of `C`, as a bilinear map in its two halves. -/
noncomputable def homMkₗ (x y : BalancedPair k C M N) (G : C) :
    (x.fst ⟶ y.fst ⊙ᵣ G) →ₗ[k] (G ⊙ₗ x.snd ⟶ y.snd) →ₗ[k] (x ⟶ y) :=
  LinearMap.mk₂ k (homMk G) (homMk_add_left G) (homMk_smul_left G) (homMk_add_right G)
    (homMk_smul_right G)

/-- Out of a pair with projective first half, the representatives at a generator of `C` span. -/
theorem lift_homMkₗ_surjective [Projective x.fst] (G : C)
    (hG : ∀ c : C, ∃ (n : ℕ) (s : Fin n → (G ⟶ c)), ∀ {d : C} (f g : c ⟶ d),
      (∀ i, s i ≫ f = s i ≫ g) → f = g) :
    Function.Surjective (TensorProduct.lift (homMkₗ x y G)) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  intro a
  suffices a ∈ LinearMap.range (TensorProduct.lift (homMkₗ x y G)) from this
  induction a using induction with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | mk c f g r =>
    refine Submodule.smul_mem _ r ?_
    obtain ⟨n, s, hs⟩ := hG c
    let e : (⨁ fun _ : Fin n ↦ G) ⟶ c := biproduct.desc s
    have : Epi e := ⟨fun u v h ↦ hs u v fun i ↦ by
      simpa [e] using congrArg (biproduct.ι (fun _ : Fin n ↦ G) i ≫ ·) h⟩
    have : Epi (y.fst ⊴ᵣ e) :=
      (MonoidalRightAction.actionLeft C y.fst).map_epi e
    let φ := Projective.factorThru f (y.fst ⊴ᵣ e)
    rw [← Projective.factorThru_comp f (y.fst ⊴ᵣ e), homMk_natural]
    have hφ : φ = ∑ i, (φ ≫ y.fst ⊴ᵣ biproduct.π (fun _ : Fin n ↦ G) i) ≫
        y.fst ⊴ᵣ biproduct.ι (fun _ : Fin n ↦ G) i := by
      simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
        ← Preadditive.comp_sum]
      have hid : (∑ i, y.fst ⊴ᵣ (biproduct.π (fun _ : Fin n ↦ G) i ≫
          biproduct.ι (fun _ : Fin n ↦ G) i)) = 𝟙 (y.fst ⊙ᵣ ⨁ fun _ : Fin n ↦ G) :=
        ((MonoidalRightAction.actionLeft C y.fst).map_sum _ _).symm.trans
          (by rw [biproduct.total]; exact CategoryTheory.Functor.map_id _ _)
      rw [hid]
      exact (Category.comp_id φ).symm
    have hsum : homMk (x := x) (y := y) _ φ (e ⊵ₗ x.snd ≫ g) = ∑ i,
        homMk _ ((φ ≫ y.fst ⊴ᵣ biproduct.π (fun _ : Fin n ↦ G) i) ≫
          y.fst ⊴ᵣ biproduct.ι (fun _ : Fin n ↦ G) i) (e ⊵ₗ x.snd ≫ g) := by
      conv_lhs => rw [hφ]
      exact map_sum ((homMkₗ x y (⨁ fun _ : Fin n ↦ G)).flip (e ⊵ₗ x.snd ≫ g)) _ _
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [homMk_natural]
    exact ⟨(φ ≫ y.fst ⊴ᵣ biproduct.π (fun _ : Fin n ↦ G) i) ⊗ₜ[k] _, TensorProduct.lift.tmul _ _⟩

/-- Morphisms out of a pair with projective first half form a finite module. -/
theorem finite_hom [Projective x.fst] (G : C)
    (hG : ∀ c : C, ∃ (n : ℕ) (s : Fin n → (G ⟶ c)), ∀ {d : C} (f g : c ⟶ d),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    [Module.Finite k (x.fst ⟶ y.fst ⊙ᵣ G)] [Module.Finite k (G ⊙ₗ x.snd ⟶ y.snd)] :
    Module.Finite k (x ⟶ y) :=
  Module.Finite.of_surjective _ (lift_homMkₗ_surjective G hG)

end Generator

variable [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

section Exact

/-- The morphism of pairs given by a morphism of the first halves. -/
noncomputable abbrev fstMap {m m' : M} (f : m ⟶ m') (n : N) :
    (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m', n⟩ :=
  pair f (𝟙 n)

/-- The morphism of pairs given by a morphism of the second halves. -/
noncomputable abbrev sndMap (m : M) {n n' : N} (g : n ⟶ n') :
    (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m, n'⟩ :=
  pair (𝟙 m) g

theorem homMk_comp_fstMap {m m' : M} (f : m ⟶ m') (n : N) (c : C) (h : x.fst ⟶ m ⊙ᵣ c)
    (l : c ⊙ₗ x.snd ⟶ n) :
    (homMk c h l : x ⟶ (⟨m, n⟩ : BalancedPair k C M N)) ≫ fstMap f n =
      homMk c (h ≫ f ⊵ᵣ c) l :=
  (homMk_comp_pair (x := x) (y := ⟨m, n⟩) (z := ⟨m', n⟩) c h l f (𝟙 n)).trans
    (by rw [Category.comp_id])

theorem homMk_comp_sndMap (m : M) {n n' : N} (g : n ⟶ n') (c : C) (h : x.fst ⟶ m ⊙ᵣ c)
    (l : c ⊙ₗ x.snd ⟶ n) :
    (homMk c h l : x ⟶ (⟨m, n⟩ : BalancedPair k C M N)) ≫ sndMap m g =
      homMk c h (l ≫ g) :=
  (homMk_comp_pair (x := x) (y := ⟨m, n⟩) (z := ⟨m, n'⟩) c h l (𝟙 m) g).trans
    (by rw [MonoidalRightAction.id_actionHomLeft, Category.comp_id])

/-- Lifting through a map: if `φ` lifts every representative, independently of the choices up to
the image of `ι`, then the image of `ι` contains the kernel of composition with `p`. -/
theorem exists_comp_eq_of_comp_eq_zero {a b d : BalancedPair k C M N} (ι : a ⟶ b) (p : b ⟶ d)
    (φ : (x ⟶ d) →ₗ[k] (x ⟶ b) ⧸ LinearMap.range (Linear.rightComp k x ι))
    (hφ : ∀ c f g, φ (homMk c f g ≫ p) = Submodule.Quotient.mk (homMk c f g))
    {e : x ⟶ b} (he : e ≫ p = 0) : ∃ e' : x ⟶ a, e' ≫ ι = e := by
  have h : φ ∘ₗ Linear.rightComp k x p =
      (LinearMap.range (Linear.rightComp k x ι)).mkQ :=
    linearMap_ext hφ
  have h' := LinearMap.congr_fun h e
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, he, map_zero] at h'
  exact (Submodule.Quotient.mk_eq_zero _).1 h'.symm

variable [RigidCategory C]

/-- Composition with an epimorphism of first halves is surjective out of a projective. -/
theorem fstMap_surjective [Projective x.fst] {m m' : M} (p : m ⟶ m') [Epi p] (n : N)
    (a : x ⟶ (⟨m', n⟩ : BalancedPair k C M N)) : ∃ b, b ≫ fstMap p n = a := by
  induction a using induction with
  | zero => exact ⟨0, zero_comp⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', Preadditive.add_comp ..⟩
  | mk c f g r =>
    have := preservesFiniteColimits_actionRight (M := M) c
    have : Epi (p ⊵ᵣ c) := (MonoidalRightAction.actionRight M c).map_epi p
    refine ⟨r • (homMk c (Projective.factorThru f (p ⊵ᵣ c)) g :
      x ⟶ (⟨m, n⟩ : BalancedPair k C M N)), ?_⟩
    rw [Linear.smul_comp, homMk_comp_fstMap, Projective.factorThru_comp]

/-- Morphisms out of a projective are exact in the first half of the target. -/
theorem fstMap_exact [Projective x.fst] (S : ShortComplex M) (hS : S.Exact) [Epi S.g] (n : N)
    (e : x ⟶ (⟨S.X₂, n⟩ : BalancedPair k C M N)) (he : e ≫ fstMap S.g n = 0) :
    ∃ e', e' ≫ fstMap S.f n = e := by
  let R := LinearMap.range (Linear.rightComp k x (fstMap (k := k) (C := C) S.f n))
  have hc : ∀ c : C, Epi (S.g ⊵ᵣ c) ∧
      (S.map (MonoidalRightAction.actionRight M c)).Exact := fun c ↦ by
    have := preservesFiniteColimits_actionRight (M := M) c
    have hk := ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel S).1 ⟨hS, inferInstance⟩).some
    have h := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel
      (S.map (MonoidalRightAction.actionRight M c))).2
        ⟨CokernelCofork.mapIsColimit _ hk (MonoidalRightAction.actionRight M c)⟩
    exact ⟨h.2, h.1⟩
  let L : ∀ c : C, (x.fst ⟶ S.X₃ ⊙ᵣ c) → (x.fst ⟶ S.X₂ ⊙ᵣ c) := fun c h ↦
    haveI := (hc c).1
    Projective.factorThru h (S.g ⊵ᵣ c)
  have hL : ∀ c h, L c h ≫ S.g ⊵ᵣ c = h := fun c h ↦ by
    have := (hc c).1
    exact Projective.factorThru_comp _ _
  have key : ∀ (c : C) (h h' : x.fst ⟶ S.X₂ ⊙ᵣ c) (l : c ⊙ₗ x.snd ⟶ n),
      h ≫ S.g ⊵ᵣ c = h' ≫ S.g ⊵ᵣ c →
        (Submodule.Quotient.mk (homMk (y := (⟨S.X₂, n⟩ : BalancedPair k C M N)) c h l) :
            _ ⧸ R) = Submodule.Quotient.mk (homMk c h' l) := fun c h h' l heq ↦ by
    rw [Submodule.Quotient.eq]
    have hd : (h - h') ≫ (S.map (MonoidalRightAction.actionRight M c)).g = 0 :=
      (Preadditive.sub_comp h h' (S.g ⊵ᵣ c)).trans (sub_eq_zero.2 heq)
    let t : x.fst ⟶ S.X₁ ⊙ᵣ c := (hc c).2.liftFromProjective (h - h') hd
    have ht : t ≫ S.f ⊵ᵣ c = h - h' := (hc c).2.liftFromProjective_comp _ hd
    refine ⟨(homMk c t l : x ⟶ (⟨S.X₁, n⟩ : BalancedPair k C M N)), ?_⟩
    rw [Linear.rightComp_apply]
    refine (homMk_comp_fstMap S.f n c t l).trans ?_
    rw [ht]
    exact map_sub ((homMkₗ x (⟨S.X₂, n⟩ : BalancedPair k C M N) c).flip l) h h'
  let φ : (x ⟶ (⟨S.X₃, n⟩ : BalancedPair k C M N)) →ₗ[k] _ ⧸ R :=
    lift (fun c ↦ LinearMap.mk₂ k (fun h l ↦ Submodule.Quotient.mk (homMk c (L c h) l))
      (fun h h' l ↦ by
        rw [← Submodule.Quotient.mk_add, ← homMk_add_left]
        exact key _ _ _ _ (by rw [Preadditive.add_comp, hL, hL, hL]))
      (fun r h l ↦ by
        rw [← Submodule.Quotient.mk_smul, ← homMk_smul_left]
        exact key _ _ _ _ (by rw [Linear.smul_comp, hL, hL]))
      (fun h l l' ↦ by rw [← Submodule.Quotient.mk_add, ← homMk_add_right])
      (fun r h l ↦ by rw [← Submodule.Quotient.mk_smul, ← homMk_smul_right]))
      fun c c' ψ h l ↦ by
        simp only [LinearMap.mk₂_apply]
        rw [← homMk_natural]
        refine key _ _ _ _ ?_
        rw [hL, Category.assoc, MonoidalRightAction.action_exchange, ← Category.assoc, hL]
  refine exists_comp_eq_of_comp_eq_zero (fstMap S.f n) (fstMap S.g n) φ (fun c f g ↦ ?_) he
  rw [homMk_comp_fstMap, lift_mk, LinearMap.mk₂_apply]
  exact key _ _ _ _ (hL _ _)

/-- Composition with an epimorphism of second halves is surjective out of a projective. -/
theorem sndMap_surjective [Projective x.snd] (m : M) {n n' : N} (p : n ⟶ n') [Epi p]
    (a : x ⟶ (⟨m, n'⟩ : BalancedPair k C M N)) : ∃ b, b ≫ sndMap m p = a := by
  induction a using induction with
  | zero => exact ⟨0, zero_comp⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', Preadditive.add_comp ..⟩
  | mk c f g r =>
    have := projective_actionLeft x.snd c
    refine ⟨r • (homMk c f (Projective.factorThru g p) :
      x ⟶ (⟨m, n⟩ : BalancedPair k C M N)), ?_⟩
    rw [Linear.smul_comp, homMk_comp_sndMap, Projective.factorThru_comp]

/-- Morphisms out of a projective are exact in the second half of the target. -/
theorem sndMap_exact [Projective x.snd] (m : M) (S : ShortComplex N) (hS : S.Exact) [Epi S.g]
    (e : x ⟶ (⟨m, S.X₂⟩ : BalancedPair k C M N)) (he : e ≫ sndMap m S.g = 0) :
    ∃ e', e' ≫ sndMap m S.f = e := by
  let R := LinearMap.range (Linear.rightComp k x (sndMap (k := k) (C := C) m S.f))
  have (c : C) : Projective (c ⊙ₗ x.snd) := projective_actionLeft x.snd c
  let L : ∀ c : C, (c ⊙ₗ x.snd ⟶ S.X₃) → (c ⊙ₗ x.snd ⟶ S.X₂) := fun c h ↦
    Projective.factorThru h S.g
  have hL : ∀ c h, L c h ≫ S.g = h := fun c h ↦ Projective.factorThru_comp _ _
  have key : ∀ (c : C) (h : x.fst ⟶ m ⊙ᵣ c) (l l' : c ⊙ₗ x.snd ⟶ S.X₂),
      l ≫ S.g = l' ≫ S.g →
        (Submodule.Quotient.mk (homMk (y := (⟨m, S.X₂⟩ : BalancedPair k C M N)) c h l) :
            _ ⧸ R) = Submodule.Quotient.mk (homMk c h l') := fun c h l l' heq ↦ by
    rw [Submodule.Quotient.eq]
    have hd : (l - l') ≫ S.g = 0 := by rw [Preadditive.sub_comp, heq, sub_self]
    refine ⟨homMk c h (hS.liftFromProjective (l - l') hd), ?_⟩
    rw [Linear.rightComp_apply, homMk_comp_sndMap, hS.liftFromProjective_comp]
    exact map_sub (homMkₗ x (⟨m, S.X₂⟩ : BalancedPair k C M N) c h) l l'
  let φ : (x ⟶ (⟨m, S.X₃⟩ : BalancedPair k C M N)) →ₗ[k] _ ⧸ R :=
    lift (fun c ↦ LinearMap.mk₂ k (fun h l ↦ Submodule.Quotient.mk (homMk c h (L c l)))
      (fun h h' l ↦ by rw [← Submodule.Quotient.mk_add, ← homMk_add_left])
      (fun r h l ↦ by rw [← Submodule.Quotient.mk_smul, ← homMk_smul_left])
      (fun h l l' ↦ by
        rw [← Submodule.Quotient.mk_add, ← homMk_add_right]
        exact key _ _ _ _ (by rw [Preadditive.add_comp, hL, hL, hL]))
      (fun r h l ↦ by
        rw [← Submodule.Quotient.mk_smul, ← homMk_smul_right]
        exact key _ _ _ _ (by rw [Linear.smul_comp, hL, hL])))
      fun c c' ψ h l ↦ by
        simp only [LinearMap.mk₂_apply]
        rw [homMk_natural]
        refine key _ _ _ _ ?_
        rw [hL, Category.assoc, hL]
  refine exists_comp_eq_of_comp_eq_zero (sndMap m S.f) (sndMap m S.g) φ (fun c f g ↦ ?_) he
  rw [homMk_comp_sndMap, lift_mk, LinearMap.mk₂_apply]
  exact key _ _ _ _ (hL _ _)

end Exact

end BalancedPair

end Canon
