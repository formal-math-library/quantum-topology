import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FlatModules

/-!
# Adic quotients of constant systems

Let the transition maps of a Weil system be isomorphisms, and let a number `ℓ` be injective on it.
Its quotients by the powers `ℓ ^ m` form an `ℓ`-adic sheaf without torsion.

## Main results

* `Supplements.WebsterWilliamson.isAdicSystem_of_isIso`
* `Supplements.WebsterWilliamson.isTorsionFree_of_flatModule`
-/

open CategoryTheory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

/-- The quotients of the objects of a projective system of isomorphisms by the powers of `c` form an
adic system. -/
theorem isAdicSystem_of_isIso {C : Type*} [Category* C] [Abelian C] {c : ℕ} {Y X : ℕᵒᵖ ⥤ C}
    (q : Y ⟶ X) [∀ m, Epi (q.app m)] (hq : ∀ m : ℕ, ∃ w : (c ^ m • 𝟙 _) ≫ q.app (op m) = 0,
      (ShortComplex.mk _ _ w).Exact) [∀ m : ℕ, IsIso (Y.map (homOfLE m.le_succ).op)] :
    IsAdicSystem c X := fun m ↦ by
  obtain ⟨w, hw⟩ := hq m
  have hX : c ^ m • 𝟙 (X.obj (op m)) = 0 := by
    rw [← cancel_epi (q.app (op m)), comp_zero, Preadditive.comp_nsmul, Category.comp_id, ← w,
      Preadditive.nsmul_comp, Category.id_comp]
  let t := Y.map (homOfLE m.le_succ).op
  have : Epi (X.map (homOfLE m.le_succ).op) :=
    epi_of_epi_fac (f := q.app (op (m + 1))) (q.naturality (homOfLE m.le_succ).op).symm
  have : Epi (ShortComplex.mk _ _ w).g := inferInstanceAs (Epi (q.app (op m)))
  have hk {Z : C} (k : X.obj (op (m + 1)) ⟶ Z) (h : (c ^ m • 𝟙 _) ≫ k = 0) :
      (c ^ m • 𝟙 _) ≫ inv t ≫ q.app _ ≫ k = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp] at h ⊢
    rw [← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul, h, comp_zero, comp_zero]
  have fac {Z : C} (k : X.obj (op (m + 1)) ⟶ Z) (h : (c ^ m • 𝟙 _) ≫ k = 0) :
      X.map (homOfLE m.le_succ).op ≫ hw.desc _ (hk k h) = k := by
    have h₁ : q.app (op m) ≫ hw.desc _ (hk k h) = inv t ≫ q.app _ ≫ k := hw.g_desc _ _
    rw [← cancel_epi (q.app (op (m + 1))), ← q.naturality_assoc, h₁, IsIso.hom_inv_id_assoc]
  exact ⟨by rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id (X.map _),
    ← Preadditive.comp_nsmul, hX, comp_zero], ⟨CokernelCofork.IsColimit.ofπ _ _
      (fun k h ↦ hw.desc _ (hk k h)) (fun k h ↦ fac k h)
        fun k h g hg ↦ (cancel_epi (X.map (homOfLE m.le_succ).op)).1 (hg.trans (fac k h).symm)⟩⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {V : Adic.ModuleSystem S F E}

/-- Systems of flat modules have no torsion. -/
theorem isTorsionFree_of_flatModule (hV : flatModule S F E V) : Adic.IsTorsionFree V := by
  intro m p s hs
  let X := V.obj.obj.a
  let t := X.map (homOfLE m.le_succ).op
  have ht : kernel.ι (ℓ • 𝟙 (X.obj (op (m + 1)))) ≫ t = 0 := by
    obtain ⟨Y, q, hq, y, hy⟩ := hV m (kernel.ι (ℓ • 𝟙 (X.obj (op (m + 1))))) (by
      rw [pow_one, ← Category.comp_id (kernel.ι _), ← Preadditive.comp_nsmul, kernel.condition])
    have h₁ : ℓ ^ m • 𝟙 (X.obj (op m)) = 0 := V.property m
    rw [← cancel_epi q, reassoc_of% hy, comp_zero, Preadditive.nsmul_comp, ← Category.comp_id t,
      ← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul, h₁, comp_zero, comp_zero]
  obtain ⟨r, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_kernel
    (ℓ • 𝟙 (X.obj (op (m + 1))))).map_of_mono_of_preservesKernel (sectionsAt p.unop) inferInstance
      inferInstance) s hs
  exact congr($(congrArg (sectionsAt p.unop).map ht) r)

/-- The quotients by the powers of `ℓ` of a Weil system, whose transition maps are isomorphisms and
where `ℓ` is injective, form an `ℓ`-adic sheaf without torsion, if they are constructible
sheaves. -/
theorem isConstructible_and_isTorsionFree_of_exact {P : WeilSystem S F (IntegerRing E)}
    [∀ m : ℕ, IsIso (P.obj.a.map (homOfLE m.le_succ).op)] (hP : Mono (ℓ • 𝟙 P)) {q : P ⟶ V.obj}
    [Epi q] {w : (scaledSystemMap S F _ ℓ).app P ≫ q = 0} (h : (ShortComplex.mk _ _ w).Exact)
    (hV : constructibleMembers S F _ V.obj) :
    Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V := by
  have hq (m : ℕᵒᵖ) : Epi ((member m).map q) := inferInstance
  have hq' : ∀ m : ℕᵒᵖ, Epi (((forgetSystem S F _).map q).app m) := hq
  refine ⟨isConstructible_iff.2 ⟨hV, @isAdicSystem_of_isIso _ _ _ _ _ _
    ((forgetSystem S F _).map q) hq' (fun m ↦ ⟨((ShortComplex.mk _ _ w).map (member (op m))).zero,
      h.map (member (op m))⟩) ‹_›⟩, isTorsionFree_of_flatModule fun m ↦ ?_⟩
  have : Mono (ℓ • 𝟙 ((member (op (m + 1))).obj P)) := by
    rw [← (member _).map_id, ← Functor.map_nsmul]
    infer_instance
  exact @hasRoots_cokernel _ _ _ _ _ _ _ this ((member (op (m + 1))).map q) (hq _)
    ((ShortComplex.mk _ _ w).map (member (op (m + 1)))).zero (h.map (member (op (m + 1))))

end Supplements.WebsterWilliamson
