import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Bifunctors exact on enough objects are exact

Let a bifunctor of abelian categories be right exact in each variable, and exact at every object
of a class whose members cover all objects. It sends a monomorphism whose cokernel is in the class
to monomorphisms, whatever the other argument. If the class contains the simple objects and all
objects have finite length, the bifunctor is exact in the second variable.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13.
-/

open CategoryTheory Limits

namespace Canon

universe v₁ v₂ u₁ u₂

variable {P : Type u₁} [Category.{v₁} P] [Abelian P] {A : Type u₂} [Category.{v₂} A] [Abelian A]
  (T : P ⥤ P ⥤ A) (D : P → Prop)
  (hl : ∀ Q, D Q → PreservesFiniteLimits (T.obj Q))
  (hr : ∀ Q, D Q → PreservesFiniteLimits (T.flip.obj Q))
  (hcover : ∀ Z, ∃ (Q : P) (π : Q ⟶ Z), Epi π ∧ D Q)
  [∀ Y, (T.obj Y).Additive] [∀ Y, (T.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteColimits (T.obj Y)] [∀ Y, PreservesFiniteColimits (T.flip.obj Y)]

include hl hr hcover

/-- The bifunctor keeps a monomorphism with cokernel and target in the class. -/
theorem eq_zero_of_exact_of_mem {K Q Z : P} (i : K ⟶ Q) (p : Q ⟶ Z) (h : i ≫ p = 0)
    (hS : (ShortComplex.mk i p h).ShortExact) (hQ : D Q) (hZ : D Z) (Y : P) {W : A}
    (g : W ⟶ (T.obj Y).obj K) (hg : g ≫ (T.obj Y).map i = 0) : g = 0 := by
  obtain ⟨Q', π, hπ, hQ'⟩ := hcover Y
  let ι := kernel.ι π
  have := hl Q' hQ'
  have := hr Z hZ
  have := hr Q hQ
  have := hS.mono_f
  have : Epi ((T.map π).app K) := inferInstanceAs (Epi ((T.flip.obj K).map π))
  have : Mono ((T.obj Q').map i) := inferInstance
  have : Mono ((T.map ι).app Z) := inferInstanceAs (Mono ((T.flip.obj Z).map ι))
  obtain ⟨W', e, he, l, hl'⟩ := surjective_up_to_refinements_of_epi ((T.map π).app K) g
  have h₁ : (l ≫ (T.obj Q').map i) ≫ (T.map π).app Q = 0 := by
    rw [Category.assoc, (T.map π).naturality, ← reassoc_of% hl', hg, comp_zero]
  let R : ShortComplex P := ShortComplex.mk ι π (kernel.condition π)
  have hR : R.Exact := ShortComplex.exact_kernel π
  have : Mono ((T.map ι).app Q) := inferInstanceAs (Mono ((T.flip.obj Q).map ι))
  have hRQ : (R.map (T.flip.obj Q)).Exact := hR.map (T.flip.obj Q)
  have : Mono (R.map (T.flip.obj Q)).f := inferInstanceAs (Mono ((T.map ι).app Q))
  let m : W' ⟶ (T.obj (kernel π)).obj Q := hRQ.lift (l ≫ (T.obj Q').map i) h₁
  have hm : m ≫ (T.map ι).app Q = l ≫ (T.obj Q').map i := hRQ.lift_f _ h₁
  have h₂ : m ≫ (T.obj (kernel π)).map p = 0 := by
    rw [← cancel_mono ((T.map ι).app Z), Category.assoc, (T.map ι).naturality, reassoc_of% hm,
      ← Functor.map_comp, h, Functor.map_zero, comp_zero, zero_comp]
  obtain ⟨-, hSR⟩ := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (T.obj (kernel π))).1 inferInstance _ hS |>.symm
  obtain ⟨W'', e', he', n₀, hn⟩ := hSR.exact_up_to_refinements m h₂
  let n : W'' ⟶ (T.obj (kernel π)).obj K := n₀
  have hn' : e' ≫ m = n ≫ (T.obj (kernel π)).map i := hn
  have h₃ : e' ≫ l = n ≫ (T.map ι).app K := by
    rw [← cancel_mono ((T.obj Q').map i), Category.assoc, Category.assoc,
      ← (T.map ι).naturality, ← reassoc_of% hn', hm]
  rw [← cancel_epi e, ← cancel_epi e', hl', comp_zero, comp_zero, reassoc_of% h₃,
    ← NatTrans.comp_app, ← T.map_comp]
  change n ≫ (T.flip.obj K).map (ι ≫ π) = 0
  rw [kernel.condition, Functor.map_zero, comp_zero]

/-- The bifunctor keeps a monomorphism with cokernel in the class. -/
theorem mono_map_of_shortExact {S : ShortComplex P} (hS : S.ShortExact) (hZ : D S.X₃) (Y : P) :
    Mono ((T.obj Y).map S.f) := by
  refine Preadditive.mono_of_cancel_zero _ fun {W} g hg ↦ ?_
  obtain ⟨Q, q, hq, hQ⟩ := hcover S.X₂
  have := hS.epi_g
  have := hS.mono_f
  let p' := q ≫ S.g
  let κ := kernel.ι p'
  let a : kernel p' ⟶ S.X₁ := hS.exact.lift (κ ≫ q) (by rw [Category.assoc, kernel.condition])
  have ha : a ≫ S.f = κ ≫ q := hS.exact.lift_f _ _
  have : Epi a := by
    rw [epi_iff_surjective_up_to_refinements]
    intro V y
    obtain ⟨V', e, he, z, hz⟩ := surjective_up_to_refinements_of_epi q (y ≫ S.f)
    have hzp : z ≫ p' = 0 := by
      rw [← Category.assoc, ← hz, Category.assoc, Category.assoc, S.zero, comp_zero, comp_zero]
    refine ⟨V', e, he, kernel.lift p' z hzp, ?_⟩
    rw [← cancel_mono S.f, Category.assoc, Category.assoc, ha, kernel.lift_ι_assoc, hz]
  have hK : (ShortComplex.mk κ p' (kernel.condition p')).ShortExact :=
    { exact := ShortComplex.exact_kernel p' }
  have : Mono ((T.obj Y).map κ) := Preadditive.mono_of_cancel_zero _ fun g' hg' ↦
    eq_zero_of_exact_of_mem T D hl hr hcover κ p' _ hK hQ hZ Y g' hg'
  have : Epi ((T.obj Y).map a) := inferInstance
  obtain ⟨W', e, he, l, hl'⟩ := surjective_up_to_refinements_of_epi ((T.obj Y).map a) g
  have h₁ : (l ≫ (T.obj Y).map κ) ≫ (T.obj Y).map q = 0 := by
    rw [Category.assoc, ← Functor.map_comp, ← ha, Functor.map_comp, ← reassoc_of% hl', hg,
      comp_zero]
  have hN : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  obtain ⟨W'', e', he', n₀, hn⟩ := ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (T.obj Y)).1 inferInstance _ hN).1.exact_up_to_refinements _ h₁
  let n : W'' ⟶ (T.obj Y).obj (kernel q) := n₀
  let j : kernel q ⟶ kernel p' := kernel.lift p' (kernel.ι q) (by
    rw [← Category.assoc, kernel.condition, zero_comp])
  have hn' : e' ≫ l = n ≫ (T.obj Y).map j := by
    rw [← cancel_mono ((T.obj Y).map κ), Category.assoc, Category.assoc, ← Functor.map_comp,
      kernel.lift_ι]
    exact hn
  have hja : j ≫ a = 0 := by
    rw [← cancel_mono S.f, Category.assoc, ha, kernel.lift_ι_assoc, kernel.condition, zero_comp]
  rw [← cancel_epi e, ← cancel_epi e', hl', comp_zero, comp_zero, reassoc_of% hn',
    ← Functor.map_comp, hja, Functor.map_zero, comp_zero]

/-- If the class contains the simple objects and objects have finite length, the bifunctor is
exact in the second variable. -/
theorem preservesFiniteLimits_of_exact_objects (hsimple : ∀ Z, Simple Z → D Z)
    (hfin : ∀ Z : P, IsArtinianObject Z ∧ IsNoetherianObject Z) (Y : P) :
    PreservesFiniteLimits (T.obj Y) := by
  suffices key : ∀ (B : P) (S : Subobject B), Mono ((T.obj Y).map S.arrow) by
    refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS ↦ ⟨?_, ?_⟩
    · exact ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 inferInstance
        S hS).1
    · have := hS.mono_f
      have h := key S.X₂ (Subobject.mk S.f)
      rw [← Subobject.underlyingIso_hom_comp_eq_mk S.f, Functor.map_comp] at h
      rw [show (T.obj Y).map S.f = (T.obj Y).map (Subobject.underlyingIso S.f).inv ≫
        ((T.obj Y).map (Subobject.underlyingIso S.f).hom ≫ (T.obj Y).map S.f) by
          rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
            Category.id_comp]]
      infer_instance
  intro B S
  have := (hfin B).1
  have := (hfin B).2
  induction S using WellFoundedGT.induction with
  | ind K ih =>
    by_cases hK : K = ⊤
    · subst hK
      infer_instance
    obtain ⟨L, hKL : K < L, hmin⟩ := wellFounded_lt.has_min {L : Subobject B | K < L}
      ⟨⊤, lt_top_iff_ne_top.2 hK⟩
    let i := K.ofLE L hKL.le
    have := ih L hKL
    have hc : Simple (cokernel i) := by
      refine ⟨fun {V} f _ ↦ ⟨fun hf h0 ↦ ?_, fun hne ↦ ?_⟩⟩
      · have : Epi (0 : V ⟶ cokernel i) := by rw [← h0]; infer_instance
        have hπ : cokernel.π i = 0 := (IsZero.of_epi_zero V (cokernel i)).eq_of_tgt _ _
        have : Epi i := Preadditive.epi_of_cancel_zero _ fun {Z} g hg ↦ by
          rw [← cokernel.π_desc i g hg, hπ, zero_comp]
        have : IsIso i := isIso_of_mono_of_epi i
        exact hKL.ne (Subobject.eq_of_comm (asIso i) (Subobject.ofLE_arrow hKL.le))
      · have : Mono ((pullback.snd f (cokernel.π i)) ≫ L.arrow) := inferInstance
        let V' := Subobject.mk ((pullback.snd f (cokernel.π i)) ≫ L.arrow)
        have hKV : K ≤ V' := Subobject.le_mk_of_comm
          (pullback.lift 0 i (by rw [zero_comp, cokernel.condition]))
          (by rw [pullback.lift_snd_assoc, Subobject.ofLE_arrow])
        have hVL : V' ≤ L := Subobject.mk_le_of_comm _ rfl
        by_cases hKV' : K = V'
        · exfalso
          refine hne ?_
          let φ := (Subobject.underlyingIso ((pullback.snd f (cokernel.π i)) ≫ L.arrow)).inv ≫
            Subobject.ofLE V' K hKV'.ge
          have hφ : φ ≫ i = pullback.snd f (cokernel.π i) := by
            rw [← cancel_mono L.arrow, Category.assoc, Subobject.ofLE_arrow]
            simp [φ, V']
          rw [← cancel_epi (pullback.fst f (cokernel.π i)), comp_zero, pullback.condition, ← hφ,
            Category.assoc, cokernel.condition, comp_zero]
        · have hVeq : V' = L := by
            by_contra hne'
            exact hmin V' (lt_of_le_of_ne hKV hKV') (lt_of_le_of_ne hVL hne')
          let ψ := Subobject.ofLE L V' hVeq.ge ≫
            (Subobject.underlyingIso ((pullback.snd f (cokernel.π i)) ≫ L.arrow)).hom
          have hψ : ψ ≫ pullback.snd f (cokernel.π i) = 𝟙 _ := by
            rw [← cancel_mono L.arrow, Category.assoc, Category.id_comp]
            simp [ψ, V']
          have hψf : (ψ ≫ pullback.fst f (cokernel.π i)) ≫ f = cokernel.π i := by
            rw [Category.assoc, pullback.condition, reassoc_of% hψ]
          have : Epi ((ψ ≫ pullback.fst f (cokernel.π i)) ≫ f) := by rw [hψf]; infer_instance
          have : Epi f := epi_of_epi (ψ ≫ pullback.fst f (cokernel.π i)) f
          exact isIso_of_mono_of_epi f
    have : Mono ((T.obj Y).map i) := mono_map_of_shortExact T D hl hr hcover
      (S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
      { exact := ShortComplex.exact_cokernel i } (hsimple _ hc) Y
    rw [← Subobject.ofLE_arrow hKL.le, Functor.map_comp]
    infer_instance

end Canon
