import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Endomorphisms that are nilpotent on the maps from compact generators

In a triangulated category with coproducts let `θ` be an endomorphism of `L` that is nilpotent on
each map from a shift of a compact generator to `L`.  Then the telescope of `θ` is zero, so `θ` is
nilpotent on each element of a value at `L` of a functor to modules that preserves coproducts.

## Main result

* `SatakeTheory.MainEquivalence.exists_map_pow_eq_zero`.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Telescope

variable [HasCoproducts.{w} C] {L : C} (θ : End L)

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasCoproducts.{w} C] in
/-- The steps of a constant sequence. -/
theorem stepTo_const (N : ℕ) : stepTo (fun _ => L) (fun _ => θ) 0 N = θ ^ N := by
  induction N with
  | zero => exact stepTo_self _ _ 0
  | succ N ih =>
    rw [← stepTo_comp _ _ N.zero_le, ih, pow_succ']
    rfl

/-- The telescope of an endomorphism that is nilpotent on the maps from compact generators. -/
theorem isIso_telescopeMap {ι : Type*} {K : ι → C}
    (hK : ∀ j, factorsFiniteSums.{w} C (K j))
    (hK' : ∀ X : C, (∀ j (i : ℤ) (f : (K j)⟦i⟧ ⟶ X), f = 0) → IsZero X)
    (h : ∀ j (i : ℤ) (f : (K j)⟦i⟧ ⟶ L), ∃ n : ℕ, f ≫ θ ^ n = 0) :
    IsIso (telescopeMap.{w} (fun _ => L) fun _ => θ) := by
  let d := telescopeMap.{w} (fun _ => L) fun _ => θ
  let ι (n : ℕ) : L ⟶ ∐ fun _ : ULift.{w} ℕ => L := Sigma.ι (fun _ : ULift.{w} ℕ => L) ⟨n⟩
  obtain ⟨Z, φ, δ, hT⟩ := distinguished_cocone_triangle d
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hK' Z fun j i f => ?_)
  have hφ (n : ℕ) : ι n ≫ φ = θ ≫ ι (n + 1) ≫ φ := by
    have h0 : ι n ≫ d ≫ φ = 0 := by
      rw [show d ≫ φ = 0 from comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
    rw [← Category.assoc, show ι n ≫ d = ι n - θ ≫ ι (n + 1) from Sigma.ι_desc _ _,
      Preadditive.sub_comp, Category.assoc] at h0
    exact sub_eq_zero.1 h0
  have hφ' (m n : ℕ) : ι m ≫ φ = (θ ^ n) ≫ ι (m + n) ≫ φ := by
    induction n with
    | zero => exact (Category.id_comp _).symm
    | succ n ih =>
      rw [ih, hφ, pow_succ']
      exact (Category.assoc _ _ _).symm
  have hfδ : f ≫ δ = 0 := by
    let e := (shiftFunctorAdd' C (i - 1) 1 i (sub_add_cancel i 1)).app (K j)
    obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.inv ≫ f ≫ δ)
    have hgd : g ≫ d = 0 := by
      refine (shiftFunctor C (1 : ℤ)).map_injective ?_
      rw [Functor.map_comp, hg, Functor.map_zero, Category.assoc, Category.assoc,
        show δ ≫ d⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, comp_zero, comp_zero]
    have hg0 : g = 0 := by
      obtain ⟨a, ha⟩ := (factorsFiniteSums.{w} C).le_shift (i - 1) (K j) (hK j) _ g
      rw [← ha, sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
      rw [← telescopeMap_telescopeTo (fun _ => L) (fun _ => θ) k, Category.assoc,
        ← Category.assoc, hgd, zero_comp]
    rw [← cancel_epi e.inv, ← hg, hg0, Functor.map_zero, comp_zero]
  obtain ⟨g, rfl⟩ : ∃ g : _ ⟶ ∐ fun _ : ULift.{w} ℕ => L, f = g ≫ φ :=
    Triangle.coyoneda_exact₃ _ hT f hfδ
  obtain ⟨a, ha⟩ := (factorsFiniteSums.{w} C).le_shift i (K j) (hK j) _ g
  rw [← ha, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
  obtain ⟨n, hn⟩ := h j i (g ≫ sigmaProj _ ⟨k⟩)
  have h0 : (g ≫ sigmaProj _ ⟨k⟩) ≫ ι k ≫ φ = 0 := by
    rw [hφ' k n, ← Category.assoc, hn, zero_comp]
  simpa using h0

end Telescope

/-- An endomorphism of `L` that is nilpotent on each map from a shift of a compact generator to `L`
is so on each value of a functor that preserves coproducts. -/
theorem exists_map_pow_eq_zero [HasCoproducts.{w} C] {ι : Type*} {K : ι → C}
    (hK : ∀ j, factorsFiniteSums.{w} C (K j))
    (hK' : ∀ X : C, (∀ j (i : ℤ) (f : (K j)⟦i⟧ ⟶ X), f = 0) → IsZero X) {L : C} (θ : End L)
    (h : ∀ j (i : ℤ) (f : (K j)⟦i⟧ ⟶ L), ∃ n : ℕ, f ≫ θ ^ n = 0) {R : Type*} [Ring R]
    (H : C ⥤ ModuleCat.{w'} R) [H.Additive]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) H] (x : H.obj L) :
    ∃ n : ℕ, H.map (θ ^ n) x = 0 := by
  let W : ULift.{w} ℕ → C := fun _ => L
  let d : ∐ W ⟶ ∐ W := telescopeMap.{w} (fun _ => L) fun _ => θ
  have : IsIso d := isIso_telescopeMap θ hK hK' h
  let S : Submodule R (H.obj (∐ W)) :=
    { carrier := {y | ∃ N : ℕ, ∀ n ≥ N, H.map (sigmaProj W ⟨n⟩) y = 0}
      zero_mem' := ⟨0, fun n _ => map_zero _⟩
      add_mem' := by
        rintro y z ⟨N, hN⟩ ⟨N', hN'⟩
        exact ⟨max N N', fun n hn => by
          rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩
      smul_mem' := by
        rintro r y ⟨N, hN⟩
        exact ⟨N, fun n hn => by rw [map_smul, hN n hn, smul_zero]⟩ }
  have hS : S = ⊤ := by
    have h0 : ModuleCat.ofHom S.mkQ = 0 := by
      refine Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit H W) _ _
        fun ⟨n⟩ => ?_
      ext z
      refine (Submodule.Quotient.mk_eq_zero S).2 ⟨n + 1, fun m hm => ?_⟩
      show (H.map (Sigma.ι W ⟨n⟩) ≫ H.map (sigmaProj W ⟨m⟩)) z = 0
      rw [← H.map_comp, ι_sigmaProj_of_ne W fun e => by cases e; omega, H.map_zero]
      rfl
    rw [← S.ker_mkQ, ← ModuleCat.hom_ofHom S.mkQ, h0]
    exact LinearMap.ker_zero
  obtain ⟨N, hN⟩ : H.map (inv d) (H.map (Sigma.ι W ⟨0⟩) x) ∈ S := hS ▸ Submodule.mem_top
  refine ⟨N, ?_⟩
  have key : θ ^ N = Sigma.ι W ⟨0⟩ ≫ inv d ≫ sigmaProj W ⟨N⟩ := by
    rw [← stepTo_const, ← telescopeMap_telescopeTo (fun _ => L) (fun _ => θ) N,
      IsIso.inv_hom_id_assoc]
    exact (Sigma.ι_desc (f := W) (fun n => stepTo (fun _ => L) (fun _ => θ) n.down N) ⟨0⟩).symm
  rw [key, H.map_comp, H.map_comp]
  exact hN N le_rfl

end SatakeTheory.MainEquivalence
